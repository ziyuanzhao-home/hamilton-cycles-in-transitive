/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Basic

/-! # Short ordered blocks on one side of a bipartite graph -/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace VT73.Ten.Shortcuts
variable {V : Type} {H : SimpleGraph V} {x y z : V} {i j : ℕ}

def Close (H : SimpleGraph V) (x y : V) (i : ℕ) : Prop :=
  ∃ p : H.Walk x y, p.length ≤ i

lemma Close.mono (h : Close H x y i) (le : i ≤ j) : Close H x y j :=
  h.imp fun _ l => l.trans le

lemma Close.flip (h : Close H x y i) : Close H y x i := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, p.length_reverse.le.trans hp⟩

lemma Close.plus (l : Close H x y i) (r : Close H y z j) : Close H x z (i+j) := by
  obtain ⟨p,h⟩ := l
  obtain ⟨q,k⟩ := r
  exact ⟨p.append q, (Walk.length_append _ _).le.trans (Nat.add_le_add h k)⟩

lemma same (x : V) (i : ℕ) : Close H x x i := ⟨Walk.nil, Nat.zero_le i⟩
end VT73.Ten.Shortcuts

namespace VT73.Ten.Layers
open VT73.Ten.Shortcuts

variable {V : Type}
def gap (f : V → ℝ) (x y : V) := |f x - f y|
lemma gap_nn (f : V → ℝ) (x y : V) : 0 ≤ gap f x y := abs_nonneg _
lemma gap_swap (f : V → ℝ) (x y : V) : gap f x y = gap f y x := abs_sub_comm _ _
lemma gap_trans (f : V → ℝ) (x y z : V) :
    gap f x z ≤ gap f x y + gap f y z := abs_sub_le _ _ _

def shore (H : SimpleGraph V) (A : Finset V) :=
  ∀ u v, H.Adj u v → (u ∈ A ↔ v ∉ A)
def two (H : SimpleGraph V) (x y : V) := ∃ a, H.Adj x a ∧ H.Adj a y

/-- Grow a rooted tree by attaching disjoint subtrees to its root. -/
inductive Grove (H : SimpleGraph V) : V → Finset V → Prop
| leaf (x) : Grove H x {x}
| attach {x y A B} : Grove H x A → Grove H y B → Disjoint A B →
    two H x y → Grove H x (A ∪ B)

variable {G H : SimpleGraph V} {x y u v : V} {A B : Finset V}

lemma Grove.root (t : Grove H x A) : x ∈ A := by
  induction t with
  | leaf => exact mem_singleton_self _
  | attach _ _ _ _ ih _ => exact mem_union_left _ ih

lemma Grove.graft (t : Grove H x A) (a : u ∈ A) (e : two H u v) (b : v ∉ A) :
    Grove H x (insert v A) := by
  induction t with
  | leaf x =>
    obtain rfl := mem_singleton.mp a
    simpa only [union_singleton] using Grove.attach (Grove.leaf u) (Grove.leaf v)
      (disjoint_singleton_right.mpr b) e
  | @attach x y A B l r d edge il ir =>
    have n := not_or.mp (mt mem_union.mpr b)
    rcases mem_union.mp a with h|h
    · rw [← insert_union]
      exact .attach (il h n.1) r (disjoint_insert_left.mpr ⟨n.2,d⟩) edge
    · rw [union_comm, ← insert_union, union_comm]
      exact .attach l (ir h n.2) (disjoint_insert_right.mpr ⟨n.1,d⟩) edge

/-- At a maximal stage each vertex in the other part has a neighbour
already reached, and each vertex in the original part is reached. -/
lemma grow (c : H.Connected) (s : shore H A) (a : x ∈ A) : Grove H x A := by
  let U := A.powerset.filter (Grove H x)
  have init : ({x} : Finset V) ∈ U :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr a), .leaf _⟩
  obtain ⟨B,hB,mx⟩ := exists_max_image U card ⟨_, init⟩
  obtain ⟨q,t⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp q
  have shut (u v : V) (hu : u ∈ B) (hv : v ∈ A) (e : two H u v) : v ∈ B := by
    by_contra n
    have le := mx (insert v B) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hv sub), t.graft hu e n⟩)
    rw [card_insert_of_notMem n] at le
    omega
  let P (z : V) := z ∈ B ∨ ∃ u ∈ B, H.Adj u z
  have step (u v : V) (e : H.Adj u v) (h : P u) : P v := by
    rcases h with h|⟨b,hb,be⟩
    · exact .inr ⟨u,h,e⟩
    · exact .inl (shut b v hb ((s v u e.symm).mpr ((s b u be).mp (sub hb))) ⟨u,be,e⟩)
  have all (z : V) : P z := by
    induction (reachable_iff_reflTransGen x z).mp (c.preconnected x z) with
    | refl => exact .inl t.root
    | tail _ e ih => exact step _ _ e ih
  suffices B = A by rwa [← this]
  apply Subset.antisymm sub
  intro z hz
  exact (all z).resolve_right (fun ⟨b,hb,e⟩ => (s b z e).mp (sub hb) hz)

/-- Variation is paid only for ordered pairs lying in the set. -/
def billOn (H : SimpleGraph V) (A B : Finset V) (f : V → ℝ) :=
  ∑ u ∈ A, ∑ v ∈ B, if two H u v then gap f u v else 0

lemma bill_join (d : Disjoint A B) (a : x ∈ A) (b : y ∈ B) (e : two H x y)
    (f : V → ℝ) :
    billOn H A A f + billOn H B B f + 2 * gap f x y ≤ billOn H (A ∪ B) (A ∪ B) f := by
  have one {C D : Finset V} {u v : V} (cu : u ∈ C) (dv : v ∈ D) (uv : two H u v) :
      gap f u v ≤ billOn H C D f := by
    let F (a b) := if two H a b then gap f a b else 0
    have pos (i j) : 0 ≤ F i j := by unfold F; split <;> simp [gap]
    calc
      _ = F u v := (if_pos uv).symm
      _ ≤ ∑ j ∈ D, F u j := single_le_sum (f := F u) (fun i _ => pos _ _) dv
      _ ≤ _ := single_le_sum (f := fun i => ∑ j ∈ D, F i j)
                  (fun i _ => sum_nonneg fun j _ => pos i j) cu
  have hs : two H y x := by obtain ⟨z,l,r⟩ := e; exact ⟨z,r.symm,l.symm⟩
  have both := add_le_add (one a b e) (one b a hs)
  rw [gap_swap f y x] at both
  have h : billOn H (A ∪ B) (A ∪ B) f =
      (billOn H A A f + billOn H A B f) + (billOn H B A f + billOn H B B f) := by
    simp only [billOn, sum_union d, sum_add_distrib]
  rw [h]
  linarith only [both]

/-- Concatenation stores the joining step, so reversing a branch does not
change its variation. -/
inductive Row (G : SimpleGraph V) : V → List V → V → ((V → ℝ) → ℝ) → Prop
| one (x : V) : Row G x [x] x (fun _ => 0)
| link {x y u v : V} {L M : List V} {a b : (V → ℝ) → ℝ} : Row G x L y a → Row G u M v b → Close G y u 6 →
    Row G x (L ++ M) v (fun f => a f + b f + gap f y u)

variable {L M : List V} {w : (V → ℝ) → ℝ}

lemma Row.reverse (q : Row G x L y w) : Row G y L.reverse x w := by
  induction q with
  | one x => simpa using Row.one (G := G) x
  | @link x y u v L M a b _ _ e ih jh =>
    rw [List.reverse_append]
    have eq : (fun f => b f + a f + gap f u y) = (fun f => a f + b f + gap f y u) := by
      funext f; rw [gap_swap f u y, add_comm (b f)]
    rw [← eq]
    exact Row.link jh ih e.flip

lemma Grove.listing (sub : H ≤ G) (t : Grove H x A) :
    ∃ L y w, Row G x L y w ∧ Close G x y 2 ∧ L.Nodup ∧ L.toFinset = A ∧
       ∀ f, w f + gap f y x ≤ billOn H A A f := by
  induction t with
  | leaf x =>
    refine ⟨[x], x, fun _ => 0, .one _, same _ _, by simp, by simp, fun f => ?_⟩
    simp [gap, billOn]
  | @attach x y A B l r d edge ih jh =>
    obtain ⟨L,u,a,lp,ld,ln,ls,lc⟩ := ih
    obtain ⟨M,v,b,rp,rd,rn,rs,rc⟩ := jh
    have xy : Close G x y 2 := by
      obtain ⟨z,h,k⟩ := edge
      exact ⟨Walk.cons (sub h) (Walk.cons (sub k) Walk.nil), le_rfl⟩
    refine ⟨_, _, _, .link lp rp.reverse ((ld.flip.plus xy).plus rd), xy, ?_, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨ln, by simpa using rn, ?_⟩
      intro v h w k eq
      subst w
      exact disjoint_left.mp d (show v ∈ A by simpa [← ls] using h)
        (show v ∈ B by simpa [← rs] using k)
    · simp only [List.toFinset_append, List.toFinset_reverse, ls, rs]
    · intro f
      have cross := bill_join d l.root r.root edge f
      linarith only [cross, lc f, rc f, gap_trans f u x v, gap_trans f x y v,
        gap_swap f y v, gap_swap f y x]

end VT73.Ten.Layers
end


noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace VT73.Ten.Layers
open VT73.Ten.Shortcuts

variable {V : Type} {G : SimpleGraph V} {x y u v : V} {L M : List V}
  {a b w : (V → ℝ) → ℝ} {k : ℕ}

lemma Row.last (t : Row G x L y w) : y ∈ L := by
  induction t with
  | one => simp
  | link _ _ _ _ h => exact List.mem_append_right _ h

lemma Row.first (t : Row G x L y w) : x ∈ L := by
  simpa using t.reverse.last

lemma Row.nonnegative (t : Row G x L y w) (f : V → ℝ) : 0 ≤ w f := by
  induction t with
  | one => exact le_rfl
  | link _ _ _ i j => exact add_nonneg (add_nonneg i j) (abs_nonneg _)

lemma Row.length_pos (t : Row G x L y w) : 0 < L.length :=
  List.length_pos_of_mem t.last

/-- A consecutive block pays for its own internal edges only. -/
lemma Row.splitAt (t : Row G x L y w) :
    ∀ m, 0 < m → m < L.length →
      ∃ (P Q : List V) (u v : V) (a b : (V → ℝ) → ℝ),
        L = P ++ Q ∧ P.length = m ∧ Row G x P u a ∧ Row G v Q y b ∧
        ∀ f, a f + b f ≤ w f := by
  induction t with
  | one =>
    intro m mp ml
    simp only [List.length_singleton] at ml
    omega
  | @link x y u v L M a b l r e il ir =>
    intro m hp lt
    rw [List.length_append] at lt
    obtain h|h|h := lt_trichotomy m L.length
    · obtain ⟨P,Q,z,d,c,g,eq,len,p,q,price⟩ := il m hp h
      refine ⟨P,Q ++ M,_,_,_,_,by rw [eq,List.append_assoc],len,p,q.link r e,fun f => ?_⟩
      linarith only [price f]
    · exact ⟨L,M,_,_,_,_,rfl,h.symm,l,r,fun f => le_add_of_nonneg_right (gap_nn _ _ _)⟩
    · obtain ⟨P,Q,z,d,c,g,eq,len,p,q,price⟩ := ir (m-L.length) (by omega) (by omega)
      refine ⟨L ++ P,Q,_,_,_,_,by rw [eq,List.append_assoc],?_,l.link p e,q,fun f => ?_⟩
      · rw [List.length_append,len]; omega
      · linarith only [price f]

lemma Row.control (t : Row G x L y w) (h : u ∈ L) :
    Close G x u (6*(L.length-1)) ∧ ∀ f, gap f x u ≤ w f := by
  induction t generalizing u with
  | one =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨same _ _, by simp [gap]⟩
  | @link x y s v L M a b l r e ih jh =>
    have hl := l.length_pos
    have hr := r.length_pos
    rw [List.length_append]
    rcases List.mem_append.mp h with eL|eR
    · refine ⟨(ih eL).1.mono (by omega),fun f => ?_⟩
      linarith only [(ih eL).2 f,r.nonnegative f,gap_nn f y s]
    have front : Close G x y (6*(L.length-1)) ∧ ∀ f, gap f x y ≤ a f :=
      ih l.last
    refine ⟨((front.1.plus e).plus (jh eR).1).mono (by omega),fun f => ?_⟩
    linarith only [gap_trans f x y u, gap_trans f y s u, front.2 f, (jh eR).2 f]

variable {A B C T : Finset V} {P : Finset (Finset V)}

structure Tiles (G : SimpleGraph V) (A : Finset V) (k : ℕ)
    (P : Finset (Finset V)) (T : Finset V) : Prop where
  last : T ∈ P
  cover : ∀ x, x ∈ A ↔ ∃ B ∈ P, x ∈ B
  unique : ∀ B ∈ P, ∀ C ∈ P, ∀ x ∈ B, x ∈ C → B = C
  size : ∀ B ∈ P, k ≤ B.card ∧ B.card < 2*k
  full : ∀ B ∈ P, B ≠ T → B.card = k
  near : ∀ B ∈ P, ∀ x y, x ∈ B → y ∈ B → Close G x y (24*k)

def Within (P : Finset (Finset V)) (z : V → V) :=
  ∀ B ∈ P, ∀ x ∈ B, z x ∈ B

lemma Tiles.sub (t : Tiles G A k P T) (b : B ∈ P) : B ⊆ A :=
  fun _ hx => (t.cover _).2 ⟨B,b,hx⟩

lemma Row.small (t : Row G x L y w) (sz : L.length ≤ 2*k) :
    (∀ u v, u ∈ L.toFinset → v ∈ L.toFinset → Close G u v (24*k)) ∧
    (∀ (f : V → ℝ) (z : V → V), (∀ u ∈ L.toFinset, z u ∈ L.toFinset) →
       ∑ u ∈ L.toFinset, gap f u (z u) ≤ 4*(k:ℝ)*w f) := by
  have h (u : V) (hu : u ∈ L.toFinset) := t.control (List.mem_toFinset.mp hu)
  constructor
  · exact fun u v hu hv => ((h u hu).1.flip.plus (h v hv).1).mono (by omega)
  intro f z hz
  have cr : (L.toFinset.card:ℝ) ≤ 2*k := by
    exact_mod_cast L.toFinset_card_le.trans sz
  calc
    _ ≤ ∑ _u ∈ L.toFinset, 2*w f := by
      apply sum_le_sum
      intro u hu
      rw [gap_swap f u (z u)]
      linarith only [gap_trans f (z u) x u, gap_swap f (z u) x, (h u hu).2 f,
        (h _ (hz u hu)).2 f]
    _ = (L.toFinset.card:ℝ) * (2*w f) := by simp
    _ ≤ (2*k:ℝ)*(2*w f) := mul_le_mul_of_nonneg_right cr (by exact mul_nonneg (by norm_num) (t.nonnegative f))
    _ = _ := by ring

lemma Tiles.adjoin (t : Tiles G A k P T) (d : Disjoint B A) (h : B.card = k)
    (near : ∀ u v, u ∈ B → v ∈ B → Close G u v (24*k)) (hk : 0 < k) :
    Tiles G (B ∪ A) k (insert B P) T := by
  have other (C) (c : C ∈ P) : Disjoint B C := d.mono_right (t.sub c)
  refine ⟨mem_insert_of_mem t.last,?_,?_,?_,?_,?_⟩
  · intro x; simp [t.cover x]
  · intro C hc D hd x cx dx
    rcases mem_insert.mp hc with rfl|c <;> rcases mem_insert.mp hd with rfl|q
    · rfl
    · exact (disjoint_left.mp (other _ q) cx dx).elim
    · exact (disjoint_left.mp (other _ c) dx cx).elim
    · exact t.unique _ c _ q x cx dx
  · intro C c
    rcases mem_insert.mp c with rfl|a
    · omega
    · exact t.size _ a
  · intro C c ne
    exact (mem_insert.mp c).elim (fun eq => (congrArg card eq).trans h) (fun b => t.full C b ne)
  · intro C c
    rcases mem_insert.mp c with rfl|a
    · exact near
    · exact t.near _ a

lemma Row.pack {x y : V} {L : List V} {w : (V → ℝ) → ℝ} (t : Row G x L y w) (kp : 0 < k) (sz : k ≤ L.length)
    (nd : L.Nodup) :
    ∃ Q T, Tiles G L.toFinset k Q T ∧ ∀ f z, Within Q z →
      ∑ a ∈ L.toFinset, gap f a (z a) ≤ 4*(k:ℝ)*w f := by
  by_cases all : L.length < 2*k
  · obtain ⟨near,cost⟩ := t.small all.le
    let B := L.toFinset
    refine ⟨{B},B,⟨mem_singleton_self _,?_,?_,?_,?_,?_⟩,?_⟩
    · simp [B]
    · intro C h D g
      exact fun _ _ _ => (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    · intro C h
      rw [mem_singleton.mp h,show B.card = L.length from List.toFinset_card_of_nodup nd]
      exact ⟨sz, all⟩
    · exact fun _ h ne => (ne (mem_singleton.mp h)).elim
    · exact fun _ h => (mem_singleton.mp h).symm ▸ near
    · exact fun f z h => cost f z (h B (mem_singleton_self _))
  obtain ⟨D,E,u,v,a,b,hl,dk,left,right,fee⟩ := t.splitAt k kp (by omega)
  have shorter : E.length < L.length := by rw [hl,List.length_append,dk]; omega
  have ek : k ≤ E.length := by rw [hl,List.length_append,dk] at all; omega
  rw [hl] at nd
  obtain ⟨dn,en,de⟩ := List.nodup_append.mp nd
  obtain ⟨Q,T,c,bound⟩ := Row.pack right kp ek en
  have dis : Disjoint D.toFinset E.toFinset := by
    apply Finset.disjoint_left.mpr
    exact fun _ i j => de _ (List.mem_toFinset.mp i) _ (List.mem_toFinset.mp j) rfl
  obtain ⟨near,pay⟩ := left.small (show D.length ≤ 2*k by omega)
  rw [hl,List.toFinset_append]
  have bk := (List.toFinset_card_of_nodup dn).trans dk
  refine ⟨_,_,c.adjoin dis bk near kp,?_⟩
  intro f z hz
  rw [sum_union dis]
  have h₁ := pay f z (hz _ (mem_insert_self _ _))
  have h₂ := bound f z (fun C h => hz C (mem_insert_of_mem h))
  exact (add_le_add h₁ h₂).trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (fee f) (by positivity))
termination_by L.length

/-- A partition into short blocks, with one possible remainder. -/
theorem short_partition {H : SimpleGraph V} (c : H.Connected) (sub : H ≤ G)
    (side : shore G A) (kp : 0 < k) (big : k ≤ A.card) :
    ∃ Q T, Tiles G A k Q T ∧ ∀ f z, Within Q z →
      ∑ u ∈ A, gap f u (z u) ≤ 4*(k:ℝ)*billOn H A A f := by
  obtain ⟨v,hv⟩ := card_pos.mp (kp.trans_le big)
  have forest := grow c (fun i j a => side i j (sub a)) hv
  obtain ⟨L,b,w,path,_,nd,eq,estimate⟩ := forest.listing sub
  have sz : k ≤ L.length := by rwa [← List.toFinset_card_of_nodup nd, eq]
  obtain ⟨Q,T,tiles,bound⟩ := path.pack kp sz nd
  rw [eq] at tiles bound
  refine ⟨Q,T,tiles,fun f z hz => (bound f z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (gap_nn f b v)).trans (estimate f)) (by positivity)

end VT73.Ten.Layers
