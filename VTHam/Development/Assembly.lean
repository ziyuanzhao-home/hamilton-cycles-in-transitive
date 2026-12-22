/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import Mathlib.Data.Nat.Log
import VTHam.Columns.Complete
import VTHam.Columns.Link
import VTHam.Columns.Loom
import VTHam.Cuts.Select
import VTHam.Development.Partitions
import VTHam.Exits.Bounds
import VTHam.Exits.Ordinary
import VTHam.Exits.PackRows
import VTHam.Front.Arrows
import VTHam.Join.Board
import VTHam.Join.Coordinates
import VTHam.Join.Ready
import VTHam.Join.Wired
import VTHam.Records.Overlap
import VTHam.Target.Double
import VTHam.Target.Lifts
import VTHam.Widths.Insertion
import VTHam.Widths.Parameters
import VTHam.Widths.Placement

section
/-!
# A4. One permutation for a pair of reflected blocks

A negative vertex uses the label at its preimage under the indicated
automorphism. Taking the identity gives separate permutations. A true
reflection gives precisely one label on the two lifts of each live vertex.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Ten.Returns

namespace VTHam.Layers.Tiling

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {A B C F : Finset V} {U W : Finset (Finset V)}
  {P R : Weight V} {d μ L : ℝ} {N : ℕ} {e : G ≃g G} {v w : V}


def pull (A : Finset V) (e : G ≃g G) (x : V) :=
  if x ∈ A then x else e.symm x

def polarity (A : Finset V) (x : V) := if x ∈ A then (1:ℝ) else -1

def face (A : Finset V) (x : V) := decide (x ∈ A)

def key (A : Finset V) (e : G ≃g G) (U W : Finset (Finset V)) (x : V) :=
  root (U ∪ W) (pull A e x)

def dead (U W : Finset (Finset V)) := (live (U ∪ W))ᶜ

def badge (np : 0 < N) (A : Finset V) (e : G ≃g G)
    (U W : Finset (Finset V)) (x : V) := label np (U ∪ W) (pull A e x)

lemma both : live (U ∪ W) = live U ∪ live W := by simp [live,union_biUnion]

lemma no_return (e : G ≃g G) (ordinary : ∀ x, e x = x) (x : V) : pull A e x = x := by
  have h : e.symm x = x := by
    apply e.injective
    simp [ordinary x]
  simp [pull,h]

namespace Board
variable (b : Board G P A F N L U W e)
include b

lemma dis : Disjoint (live U) (live W) :=
  disjoint_left.mpr fun _ m n => mem_compl.mp (b.right n) (b.left m)

lemma all : Pack G P N (2*L) (U ∪ W) := b.first.combine b.second b.dis

lemma total : (live U).card = (live W).card := by
  rw [b.first.size,b.second.size,b.count_left,b.count_right]

lemma frozen : F ⊆ dead U W := by
  intro x h
  rw [dead,mem_compl,both,mem_union]
  exact fun l => l.elim (fun m => disjoint_left.mp b.good m h)
    (fun m => disjoint_left.mp b.still m h)

lemma few : (dead U W).card ≤ 2*(F.card + 2)*N := by
  have all' := card_add_card_compl A
  have eq := b.equal
  have cap := remainder A F b.pos
  rw [dead,card_compl,both,card_union_of_disjoint b.dis,← b.total,b.first.size,b.count_left]
  rw [show 2*(F.card+2)*N = 2*((F.card+2)*N) by ring]
  omega

lemma sides (supp : Metric.OnGraph G P) : Sides P (polarity A) := by
  have flip (x y : V) (h : G.Adj x y) : polarity A x = -polarity A y := by
    by_cases m : y ∈ A
    · simp [polarity,b.shore_left x y h,m]
    simp [polarity,b.shore_left x y h,m]
  exact ⟨fun x => by unfold polarity; split <;> simp,
    fun x y t => flip x y (of_not_not fun n => t.ne' (supp x y n))⟩

lemma balance (supp : Metric.OnGraph G P) : ∑ x ∈ dead U W, polarity A x = 0 := by
  have eq (x : V) : x ∈ dead U W ↔ x ∉ live U ∧ x ∉ live W := by simp [dead,both]
  have l : (dead U W).filter (· ∈ A) = A \ live U := by
    ext x
    rw [mem_filter,eq,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,fun w => mem_compl.mp (b.right w) h.1⟩,h.1⟩⟩
  have r : (dead U W).filter (· ∉ A) = Aᶜ \ live W := by
    ext x
    rw [mem_filter,eq,mem_sdiff,mem_compl]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun u => h.1 (b.left u),h.2⟩,h.1⟩⟩
  have sizes : ((dead U W).filter (· ∈ A)).card = ((dead U W).filter (· ∉ A)).card := by
    rw [l,r,card_sdiff_of_subset b.left,card_sdiff_of_subset b.right,b.total,b.equal]
  have t (x : V) : polarity A x = (if x ∈ A then (1:ℝ) else 0) - (if x ∉ A then 1 else 0) := by
    by_cases h : x ∈ A <;> simp [polarity,h]
  simp only [t,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,sizes,sub_self]

lemma homogeneous (m : B ∈ U ∪ W) (x : v ∈ B) (y : w ∈ B) : v ∈ A ↔ w ∈ A := by
  rcases mem_union.mp m with m|m
  · exact iff_of_true (b.left ((present _).mpr ⟨_,m,x⟩)) (b.left ((present _).mpr ⟨_,m,y⟩))
  exact iff_of_false (mem_compl.mp (b.right ((present _).mpr ⟨_,m,x⟩)))
    (mem_compl.mp (b.right ((present _).mpr ⟨_,m,y⟩)))

lemma preserves (x : V) : root (U ∪ W) x ∈ A ↔ x ∈ A := by
  by_cases m : x ∈ live (U ∪ W)
  · exact b.homogeneous (owned m) (root_mem _ _) (contains _ _)
  rw [inactive m]

lemma corresponding (m : B ∈ U ∪ W) :
    ∃ C ∈ U ∪ W, Set.BijOn (pull A e) (↑B : Set V) (↑C : Set V) := by
  have self (f : ∀ x ∈ B, pull A e x = x) :
      ∃ C ∈ U ∪ W, Set.BijOn (pull A e) (↑B : Set V) (↑C : Set V) := by
    refine ⟨B,m,fun x h => by rw [f x h]; exact h,?_,?_⟩
    · intro x h y k j
      rwa [f x h,f y k] at j
    exact fun x h => ⟨x,h,f x h⟩
  rcases b.reflected with ord|⟨_,swap,_⟩
  · exact self fun x _ => no_return e ord x
  rcases mem_union.mp m with h|h
  · exact self fun x l => if_pos (b.left ((present _).mpr ⟨_,h,l⟩))
  have f (x : V) (k : x ∈ B) : pull A e x = e.symm x :=
    if_neg (mem_compl.mp (b.right ((present _).mpr ⟨_,h,k⟩)))
  rw [swap] at h
  obtain ⟨C,c,rfl⟩ := mem_image.mp h
  refine ⟨C,mem_union_left _ c,fun x l => ?_,?_,?_⟩
  · rw [f x l]
    exact (in_carry e).mp l
  · intro x a y d eq
    rw [f x a,f y d] at eq
    exact e.symm.injective eq
  intro y k
  have v : e y ∈ carry e C := (in_carry e).mpr (by simpa using (show y ∈ C from k))
  exact ⟨e y,v,by rw [f _ v]; simp⟩

lemma active (m : v ∈ live (U ∪ W)) : pull A e v ∈ live (U ∪ W) := by
  obtain ⟨C,c,f⟩ := b.corresponding (owned m)
  exact (present _).mpr ⟨C,c,f.1 (contains _ _)⟩

lemma key_root (x : V) : key A e U W (root (U ∪ W) x) = key A e U W x := by
  by_cases m : x ∈ live (U ∪ W)
  · obtain ⟨C,c,f⟩ := b.corresponding (owned m)
    exact b.all.same_root c (f.1 (root_mem _ _)) (f.1 (contains _ _))
  rw [inactive m]

lemma bij (x : V) (m : (Triples.block (dead U W) (root (U ∪ W)) x).Nonempty) :
    Set.BijOn (badge b.pos A e U W)
      (↑(Triples.block (dead U W) (root (U ∪ W)) x) : Set V) Set.univ := by
  obtain ⟨C,c,f⟩ := b.corresponding (b.all.identify x m)
  exact (b.all.bijective b.pos c).comp f

lemma distinct_pull (adj : G.Adj v w) : pull A e v ≠ pull A e w := by
  rcases b.reflected with ord|⟨_,_,no⟩
  · rw [no_return e ord,no_return e ord]
    exact adj.ne
  have h := b.shore_left v w adj
  by_cases a : w ∈ A
  · rw [pull,pull,if_neg (mt h.mp (not_not.mpr a)),if_pos a]
    intro eq
    have r : e w = v := by rw [← eq]; simp
    exact no w (r.symm ▸ adj.symm)
  rw [pull,pull,if_neg a,if_pos (h.mpr a)]
  intro eq
  have r : e v = w := by rw [eq]; simp
  exact no v (r.symm ▸ adj)

lemma same_key_forces (adj : G.Adj v w) (m : v ∈ live (U ∪ W))
    (eq : key A e U W v = key A e U W w) :
    badge b.pos A e U W v ≠ badge b.pos A e U W w ∧ ¬ (∀ x, e x = x) := by
  refine ⟨fun h => b.distinct_pull adj (b.all.distinct b.pos (b.active m) eq h),?_⟩
  intro id'
  unfold key at eq
  rw [no_return e id',no_return e id'] at eq
  have h : v ∈ A ↔ w ∈ A := by rw [← b.preserves v,eq,b.preserves]
  have opp := b.shore_left v w adj
  by_cases m : v ∈ A
  · exact opp.mp m (h.mp m)
  exact m (opp.mpr (mt h.mpr m))

lemma limit (x : V) : (fiber (key A e U W) x).card ≤ 2*N := by
  let T := fiber (root (U ∪ W)) x
  have sub : fiber (key A e U W) x ⊆ T ∪ carry e T := by
    intro v m
    have h : pull A e v ∈ T := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    unfold pull at h
    split at h
    · exact mem_union_left _ h
    exact mem_union_right _ ((in_carry e).mpr h)
  have sz : T.card ≤ N := b.all.fiber_size b.pos x
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [carry_size]
  omega

lemma site (u : Smoothing G R P d μ) (dp : 1 ≤ d) (short : ((24*N:ℕ):ℝ) ≤ L) :
    Triples.Site G R P d μ (2*L) (key A e U W) (root (U ∪ W)) (polarity A) := by
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from b.pos)
  push_cast at short
  refine ⟨u,dp,b.sides u.support,by linarith only [np,short],fun i => ?_,
    b.key_root,fun x => ?_,fun x => ?_,b.all.loss⟩
  · have z : ((fiber (key A e U W) i).card:ℝ) ≤ 2*N := by exact_mod_cast b.limit i
    linarith only [z,np,short]
  · linarith only [b.all.col b.pos x,np,short]
  obtain ⟨w,h⟩ := b.all.visits x
  refine ⟨w,?_⟩
  have le : (w.length:ℝ) ≤ 24*N := by exact_mod_cast h
  linarith only [le,np,short]

def deck {J : Type} (supp : Metric.OnGraph G P) (n : 1025 ≤ N)
    (target : J → Bool → Finset (Fin N)) (width : J → ℝ)
    (pos : ∀ j, 0 < width j) (cap : ∀ j, width j ≤ 1)
    (size : ∀ j s, ((target j s).card:ℝ) = width j*N)
    (apart : ¬ (∀ x, e x = x) → ∀ i j u v, u ≠ v → Disjoint (target i u) (target j v)) :
    Triples.Deck P J (Fin N) (key A e U W) (root (U ∪ W)) (polarity A) (dead U W) where
  label := badge b.pos A e U W
  target j v := target j (face A v)
  width := width
  pos := pos
  cap := cap
  exact_size j v := by rw [Fintype.card_fin]; exact size j _
  large := by rw [Fintype.card_fin]; exact_mod_cast n
  balance := b.balance supp
  key_root := b.key_root
  sign_root v := by simp [polarity,b.preserves v]
  same j v := by simp [face,b.preserves v]
  bijective := b.bij
  distinct := by
    intro v w h a _ eq
    have adj : G.Adj v w := Classical.byContradiction fun z => h.ne' (supp v w z)
    have l : v ∈ live (U ∪ W) := not_not.mp (mt mem_compl.mpr a)
    obtain ⟨f,g⟩ := b.same_key_forces adj l eq
    exact ⟨f,fun i j => apart g i j _ _ (by
      by_cases m : w ∈ A <;> simp [face,b.shore_left v w adj,m])⟩

end Board
end VTHam.Layers.Tiling
end
end

section
/-!
# From the calibrated receivers to the two kinds of insertion

Both projected matchings and the division of tips are chosen here.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns Chvatal Chvatal.SwitchPath
open scoped Classical

variable {V J : Type} [Fintype V] [Fintype J] {G R Q J₀ : SimpleGraph V}
    {r : V → ℕ} {c : ℕ} {I T P E W : Set V} {σ : V → ℝ}
    {U D : Finset V} {M : J → SimpleGraph V}

/-- An A step with no ordinary layer still carries its held pairs. -/
def vacant (V : Type*) : Stage V := ⟨⊥,⊥,⊥,⊥,⊥,⊥,⊥⟩

def vacantPlacement (V : Type*) : Placement (vacant V) ∅ ∅ where
  source := ∅
  inside := ∅
  hit := ∅
  localTip := ∅
  extended := ∅
  further := ∅
  remoteTip := ∅
  fixed := ∅
  unusedO := ∅
  unusedG := ∅
  refY _ := by simp [valency,vacant,mass]
  refO _ := by simp [valency,vacant,mass]
  refG _ := by simp [valency,vacant,mass]
  first _ := by simp [valency,vacant,mass]
  cycle _ := by simp [valency,vacant,mass]
  second _ := by simp [valency,vacant,mass]
  held _ := by simp [valency,vacant,mass]
  tips _ := by simp [mass]
  unused _ := by simp [mass]

structure Assignment (r : V → ℕ) (c : ℕ) (G : SimpleGraph V) (σ : V → ℝ)
    (U D : Finset V) (I T P : Set V) (Q : SimpleGraph V) (M : J → SimpleGraph V) where
  site : Site (↑U : Set V) (↑D : Set V) I T P
  side : Cross σ G
  test : RankTest r c σ (↑U : Set V) (↑D : Set V)
  stage : Stage V
  placement : Placement stage I T
  cover : ∀ i, stage.graph i ≤ ⨆ j, M j
  columns : (⨆ j, M j) ≤ G
  q : Q ≤ ⨆ j, M j
  count : valency Q = mass P
  omit₁ : Finset V
  omit₂ : Finset V
  first : ReceiverData G σ U omit₁ (I ∪ T ∪ P) M (fun _ => 11)
  second : ReceiverData G σ D omit₂ (I ∪ T ∪ P) M (fun _ => 10)

namespace Assignment

lemma choose (a : Assignment r c G σ U D I T P Q M) :
    ∃ (A : Set V) (F H : SimpleGraph V), A ⊆ T ∧
      Realized G (↑U : Set V) (firstDemand I A P) F ∧
      Realized G (↑D : Set V) (secondDemand I T A) H := by
  obtain ⟨A,F,H,h,f,g,_⟩ := insertion a.site a.placement (a.side.sub a.columns)
    a.cover a.q a.count (a.q.trans a.columns) a.first a.second
  exact ⟨_,_,_,h,f,g⟩

/-- In A the set T is free on the ordinary cycles. R is the global
matching of held pairs, of which Q is the part at this step. -/
theorem firstTable (a : Assignment r c G σ U D I T P Q M) {Z : Set V}
    (fit : a.first.supports ⊔ a.second.supports ≤ J₀)
    (whole : valency R = mass Z) (keep : Q ≤ R) (away : Disjoint T Z) :
    Ready r c R ⊥ G J₀ ((↑U : Set V) ∪ ↑D ∪ (T ∪ P) ∪ I) (↑U ∪ ↑D) (T ∪ P) := by
  obtain ⟨A,F,H,h,f,g,lf,lh⟩ := insertion_inside a.site a.placement
    (a.side.sub a.columns) a.cover a.q a.count a.first a.second
  refine ⟨_,_,bot_le,sup_le f.allowed g.allowed,(sup_le_sup lf lh).trans fit,
    ⟨a.site.panel h f g a.side a.test ?_⟩⟩
  intro x y hx e
  have xp := hx.resolve_left (fun ht => Set.disjoint_left.mp away ht (vertex_of_mass whole e))
  have edge := otherEnd_adj a.count xp
  have eq := (otherEnd_unique whole (keep edge)).symm.trans (otherEnd_unique whole e)
  have xy : Q.Adj x y := eq ▸ edge
  exact ⟨xp,vertex_of_mass a.count xy.symm,a.columns (a.q xy)⟩

/-- In B there are no held pairs in the insertion. The construction
retains the entire extension graph as an explicit lower bound. -/
theorem secondTable (a : Assignment r c G σ U D I T ∅ ⊥ M)
    {Z N : SimpleGraph V} (b : Harness Z N W T E) (allowed : Z ≤ G)
    (meet : ((↑U : Set V) ∪ ↑D ∪ T ∪ I) ∩ W = T) :
    Ready r c ⊥ Z G ⊤ ((↑U : Set V) ∪ ↑D ∪ T ∪ I ∪ W) (↑U ∪ ↑D) E := by
  obtain ⟨A,F,H,h,f,g⟩ := a.choose
  refine ⟨_,_,le_sup_right,sup_le (sup_le f.allowed g.allowed) allowed,le_top,
    ⟨a.site.extended h f g a.side a.test b meet ?_⟩⟩
  exact fun _ _ _ e => e

theorem extensions {X : Type*} {p : X → SwitchPath G}
    (a : Assignment r c G σ U D I (targets p) ∅ ⊥ M)
    (dis : SwitchPath.Separated p)
    (meet : ((↑U : Set V) ∪ ↑D ∪ targets p ∪ I) ∩
      (sources p ∪ targets p ∪ middle p) = targets p) :
    Ready r c ⊥ (unionGraph p) G ⊤ ((↑U : Set V) ∪ ↑D ∪ targets p ∪ I ∪
      (sources p ∪ targets p ∪ middle p)) (↑U ∪ ↑D) (sources p) :=
  a.secondTable (harness dis).flip (unionGraph_le p) meet

end Assignment

end VTHam.Join.Cancel
end
end

section
/-! # Column zero and the last column of a table -/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Target Chvatal Chvatal.SwitchPath
open scoped Classical

section Ends

variable {V : Type*} [Fintype V] {G R J₀ : SimpleGraph V}
    {r : V → ℕ} {c : ℕ} {I T E U D W Y : Set V} {σ : V → ℝ}

namespace Ready

theorem referenceReturn (real : ∃ F, F ≤ G ⊓ J₀ ∧ valency F = mass T)
    (high : ∀ x ∈ T, c ≤ r x + r x) :
    Ready r c R ⊥ G J₀ T T ∅ := by
  obtain ⟨F,ok,h⟩ := real
  exact ⟨F,F,bot_le,ok.trans inf_le_left,ok.trans inf_le_right,⟨Panel.zeroMatching R h high⟩⟩

theorem finalStep (h : Channels σ U D T Y) (sep : Disjoint U D)
    (side : Cross σ G)
    (one : ∃ F, F ≤ G ⊓ J₀ ∧ valency F = mass U)
    (two : ∃ H, H ≤ G ⊓ J₀ ∧ valency H = mass D)
    {Z N : SimpleGraph V} (b : Harness Z N W Y E) (allowed : Z ≤ G) (short : N ≤ J₀)
    (meet : (T ∪ Y) ∩ W = Y)
    (ordinary : ∀ ⦃x y⦄, x ∈ E → ¬R.Adj x y) :
    Ready r c R Z G J₀ (T ∪ Y ∪ W) T E := by
  obtain ⟨F,okf,f⟩ := one
  obtain ⟨H,okh,g⟩ := two
  have real := sup_le okf okh
  obtain ⟨d,cross⟩ := h.paired sep f g (side.sub (real.trans inf_le_left))
  exact ⟨_,_,le_sup_right,sup_le (real.trans inf_le_left) allowed,sup_le (real.trans inf_le_right) short,
    ⟨lastColumn r c d h.apart cross b meet ordinary⟩⟩

theorem attachments {J : Type*} {p : J → SwitchPath G}
    (h : Channels σ U D T (sources p)) (sep : Disjoint U D)
    (side : Cross σ G)
    (one : ∃ F, F ≤ G ⊓ J₀ ∧ valency F = mass U)
    (two : ∃ H, H ≤ G ⊓ J₀ ∧ valency H = mass D)
    (dis : SwitchPath.Separated p) (short : chords p ≤ J₀)
    (meet : (T ∪ sources p) ∩ (sources p ∪ targets p ∪ middle p) = sources p)
    (ordinary : ∀ ⦃x y⦄, x ∈ targets p → ¬R.Adj x y) :
    Ready r c R (unionGraph p) G J₀
      (T ∪ sources p ∪ (sources p ∪ targets p ∪ middle p)) T (targets p) :=
  finalStep h sep side one two (harness dis) (unionGraph_le p) short meet ordinary

end Ready

end Ends

section Reserve

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
    {G Q : SimpleGraph V} {r : V → ℕ} {c : ℕ} {I : Set V} {σ : V → ℝ}
    {U D W S : Finset V} {M : J → SimpleGraph V} {m : J → ℕ} {b : V → Bool}

/-- For B this uses the charge supplied by wired_paid and keeps the
prescribed graph as both a lower and an induced upper bound. -/
theorem Ready.absorbed (receiver : ReceiverData G σ U D (I ∪ (↑W : Set V)) M m)
    (pay : Paid (signed σ (fun v => 2 * mass I v)) M m)
    (sep : Disjoint I (↑W : Set V)) (frozen : W ⊆ D)
    (balance : onSide W Q b true = onSide W Q b false)
    (sign : ∀ v ∈ W, σ v = if b v then 1 else -1)
    (hp : Matching S Q) (prescribed : S ⊆ W)
    (high : ∀ x ∈ (↑U : Set V), c ≤ r x + r x) :
    Ready r c ⊥ Q (guarded G Q (↑S : Set V)) ⊤
      ((↑U : Set V) ∪ (I ∪ ↑W)) (↑U : Set V) ∅ := by
  obtain ⟨K,links,ok,_,exactOn⟩ :=
    absorption receiver pay sep frozen balance sign hp prescribed
  refine ⟨_,_,?_,guarded_of_exact ok ?_,le_top,⟨Panel.zero ⊥ links high⟩⟩
  · intro x y e
    exact (exactOn x (hp.supported e).1 y (hp.supported e).2).mpr e
  · exact fun x hx y hy => (exactOn x hx y hy).mp

end Reserve

end VTHam.Join.Cancel
end
end

section
/-!
# A6. Expansion for packing

Only apply the packing graph inside a registered layer. Every induced
subgraph without a small core has external neighborhood at least half
the size of any given subset.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation

namespace VTHam.Layers.Dense
open Incidence

variable {V : Type} [Fintype V] {G J H : SimpleGraph V} {S A B U : Finset V}
  {P R W : Weight V} {ε q μ δ : ℝ} {d M : ℕ} {v w : V}

open Sampling Triples VT73.Ten.Layers

variable {T : SimpleGraph V} {c τ p η D : ℝ}

structure Walk (G H : SimpleGraph V) (R W : Weight V) (d : ℕ) (c ε : ℝ) : Prop where
  low : ε ≤ c
  high : c ≤ 1
  supp : Metric.OnGraph G W
  bound : ∀ v w, W.w v w ≤ 1/(ε*d)
  edge : ∀ v w, (if H.Adj v w then R.w v w else 0) = c * W.w v w

theorem Frequent.walk [Nonempty V] (h : Frequent G H d M ε)
    (u : Metric.Uniform G R (d:ℝ)) (reg : Regular G d) (ep : 0 < ε) :
    ∃ W c, Walk G H R W d c ε := by
  obtain ⟨n,s,b⟩ := h.degree
  have dp := u.pos
  have pos := mul_pos ep dp
  have np := pos.trans_le b
  obtain ⟨W,z⟩ := Metric.uniform_exists s (Nat.cast_pos.mp np)
  refine ⟨W,(n:ℝ)/d,(le_div_iff₀ dp).mpr b,?_,?_,?_,?_⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    have sub : H.neighborSet v ⊆ G.neighborSet v := fun _ e => h.sub e
    have le := Set.ncard_le_ncard sub
    rw [s,reg] at le
    exact (div_le_one dp).mpr (Nat.cast_le.mpr le)
  · intro v w no
    exact z.supp _ _ (fun e => no (h.sub e))
  · intro v w
    exact (z.cap v w).trans (one_div_le_one_div_of_le pos b)
  intro v w
  by_cases a : H.Adj v w
  · rw [if_pos a,u.edge _ _ (h.sub a),z.edge _ _ a]
    field_simp
  rw [if_neg a,z.supp _ _ a,mul_zero]

lemma mask_mass (P : Weight V) (H : SimpleGraph V) (m : v ∈ U) :
    Sampling.mass P H U v = P.mass v (U.filter (H.Adj v)) := by
  rw [Sampling.mass,Weight.mass,← sum_sel (U.filter (H.Adj v))]
  refine sum_congr rfl fun y _ => ?_
  by_cases n : y ∈ U <;> by_cases e : H.Adj v y <;> simp [Mask,sel,m,n,e]

lemma Walk.rows {X : Weight V} (walk : Walk G H R W d c ε)
    (s : Smoothing G R P (d:ℝ) μ) (mix : P = Metric.mix R X s.pos.le s.small)
    (ep : 0 < ε) (rows : RowsOK W U p η) (m : v ∈ U) :
    |Sampling.mass P H U v - c*p| ≤ η+μ := by
  let S := U.filter (H.Adj v)
  have eq : R.mass v S = c * W.mass v U := by
    unfold Weight.mass S
    rw [sum_filter,Finset.mul_sum]
    exact sum_congr rfl fun w _ => walk.edge _ _
  have n := ep.le.trans walk.low
  have h : |c * W.mass v U - c*p| ≤ η := by
    rw [← mul_sub,abs_mul,abs_of_nonneg n]
    exact (mul_le_of_le_one_left (abs_nonneg _) walk.high).trans (rows v)
  rw [mask_mass P H m,mix]
  refine (abs_sub_le _ (R.mass v S) _).trans ?_
  rw [add_comm η]
  exact add_le_add (perturb R X s.pos.le s.small v S) (by rwa [eq])

structure Degrees (T : SimpleGraph V) (U : Finset V) (D : ℝ) : Prop where
  pos : 0 < D
  inside : ∀ v w, T.Adj v w → v ∈ U
  lower : ∀ v ∈ U, 98/100*D ≤ ((T.neighborSet v).ncard:ℝ)
  upper : ∀ v, ((T.neighborSet v).ncard:ℝ) ≤ 102/100*D

theorem Walk.degrees {X : Weight V} (walk : Walk G H R W d c ε)
    (s : Smoothing G R P (d:ℝ) μ) (mix : P = Metric.mix R X s.pos.le s.small)
    (ep : 0 < ε) (rows : RowsOK W U p η) (pp : 0 < p)
    (sample : Support G R P H U τ (c*p) D T)
    (small : τ ≤ 1) (tiny : quarter D *162 ≤ 1/100)
    (err : η+μ ≤ ε*p/100) : Degrees T U D := by
  have kp := sample.positive
  have cp := mul_pos (ep.trans_le walk.low) pp
  have bound (x : V) (m : x ∈ U) :
      |((T.neighborSet x).ncard:ℝ)/D-1| ≤ 2/100 := by
    have a := sample.degree s small x
    have h : |Sampling.mass P H U x/(c*p)-1| ≤ 1/100 := by
      rw [div_sub_one cp.ne',abs_div,abs_of_pos cp,div_le_iff₀ cp]
      linarith only [walk.rows s mix ep rows m,err,mul_le_mul_of_nonneg_right walk.low pp.le]
    have b : Sampling.mass P H U x/(c*p) + 160 ≤ 162 := by
      linarith only [(abs_le.mp h).2]
    refine (abs_sub_le _ (Sampling.mass P H U x/(c*p)) _).trans ?_
    linarith only [a,h,tiny,mul_le_mul_of_nonneg_left b (quarter_pos kp).le]
  refine ⟨kp,sample.inside,fun x m => ?_,fun x => ?_⟩
  · rw [← le_div_iff₀ kp]
    linarith only [(abs_le.mp (bound x m)).1]
  by_cases m : x ∈ U
  · rw [← div_le_iff₀ kp]
    linarith only [(abs_le.mp (bound x m)).2]
  rw [Cross.no_neighbors sample.inside _ m]
  simp only [Nat.cast_zero]
  positivity

lemma outgoing (G : SimpleGraph V) (S : Finset V) :
    (∑ v ∈ S, ((G.neighborSet v).ncard:ℝ)) =
      ordered G S + ∑ v ∈ S, ∑ w ∈ Cross.neighbors G S \ S, Incidence.count G v w := by
  have d : Disjoint S (Cross.neighbors G S \ S) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  rw [ordered,← sum_add_distrib]
  refine sum_congr rfl fun v m => ?_
  rw [← sum_union d,← Incidence.degree]
  symm
  refine sum_subset (subset_univ _) fun w _ n => ?_
  have no : ¬ G.Adj v w := by
    intro e
    exact n (mem_union.mpr (or_iff_not_imp_left.mpr fun z => mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,v,m,e⟩,z⟩))
  exact if_neg no

lemma Degrees.incoming (a : Degrees T U D) (S Y : Finset V) :
    ∑ v ∈ S, ∑ w ∈ Y, Incidence.count T v w ≤ (Y.card:ℝ)*(102/100*D) := by
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w _ => ?_
  refine le_trans ?_ (a.upper w)
  rw [← Incidence.degree]
  simp_rw [show ∀ v, Incidence.count T v w = Incidence.count T w v from
    fun v => transposed T v w]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by unfold Incidence.count; split <;> norm_num)

lemma Degrees.max (a : Degrees T U D) (x : V) : ((T.neighborSet x).ncard:ℝ) ≤ 2*D := by
  linarith only [a.pos,a.upper x]

theorem expansion (h : Frequent G H d M ε) (ep : 0 < ε)
    (sample : T ≤ H) (a : Degrees T U D) (sz : 1000*q ≤ ε*D)
    (sub : S ⊆ U) (none : ∀ A ⊆ S, A.card ≤ M → ¬Core T A q) :
    S.card ≤ 2 * (Cross.neighbors T S \ S).card := by
  have le := h.sparse T sample S q none
  have ratio : 2*q*(1/ε) ≤ D/500 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ ep]
    linarith only [sz]
  have inner := le.trans (mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg _))
  have l : (S.card:ℝ)*(98/100*D) ≤ ∑ v ∈ S, ((T.neighborSet v).ncard:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun v m => a.lower v (sub m)
  rw [outgoing T S] at l
  have f := a.incoming S (Cross.neighbors T S \ S)
  have p : (S.card:ℝ) ≤ 2 * ((Cross.neighbors T S \ S).card:ℝ) := by
    apply le_of_mul_le_mul_right _ a.pos
    linarith only [l,f,inner,mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) a.pos.le]
  exact_mod_cast p

end VTHam.Layers.Dense
end
end

section
/-!
# Uniform constants for the layer construction

The variables are in the order in which they are fixed. First choose t
and then ε, q₀, D₀ and β independently of the list of layer requests.
After fixing the list it suffices to supply its positive minimum u, block
size N and query count C. Finally take μ and γ small and the degree large.
-/

noncomputable section
open Finset Real Filter
open scoped Classical
open VT73

namespace VTHam.Layers.Parameters
open Sampling Triples

def q (t : ℕ) : ℝ := 1/(t:ℝ)^8

def price (t D : ℕ) (ε : ℝ) := 100000*((t:ℝ)+D)/ε

def beta (t D : ℕ) (ε : ℝ) := 1/(100*price t D ε)

structure Large (t : ℕ) : Prop where
  tp : 1 ≤ t
  ready : ∀ x : ℝ, (t:ℝ) ≤ x → Sampling.Ready x
  small : quarter (t:ℝ) ≤ 1/1000000000
  tiny : q t ≤ 1/100

structure Start (t q₀ D : ℕ) (ε : ℝ) : Prop extends Large t where
  ep : 0 < ε
  es : 8*ε ≤ (q t)^8
  cap : ε ≤ 1/2
  min_degree : 0 < q₀
  density : 1000*(q₀:ℝ) ≤ ε*D
  larger : t ≤ D

def L (N t : ℕ) : ℝ := 64*(N:ℝ)*t^2
def budget (N t : ℕ) : ℝ := 2*(L N t)^10

def k (d : ℕ) := Data.rank (d:ℝ)
def m (d : ℕ) := (k d)^2

def err (d h : ℕ) := 1/(k d:ℝ)^2+(h:ℝ)*(1/(d:ℝ))

def high (d h : ℕ) (ε μ : ℝ) := 1/(k d:ℝ)^2+(h:ℝ)*(1/(ε*d))+μ

def ice (d h : ℕ) (μ u : ℝ) :=
  67*((h:ℝ)*((1+8/u)*100000/(μ*d))+4*μ)

/-- Here h is the number of excluded ambient vertices, including both
copies in the double cover. The number C bounds both the number of requests
and the number of pairs consisting of one receiver and one query. -/
structure Fits (t D N C d h : ℕ) (ε μ u : ℝ) : Prop where
  mp : 0 < μ
  ms : μ ≤ 1/2
  up : 0 < u
  us : u ≤ 1
  np : 0 < N
  dp : 1 ≤ d
  block : N ≤ d
  spare : 2*h ≤ d
  scale : Data.Scale (budget N t) (k d:ℝ) (d:ℝ) μ (m d)
  high_rank : 32 ≤ (k d:ℝ)
  blocks : ((2*N:ℕ):ℝ) ≤ k d
  tests : (C:ℝ) ≤ (k d:ℝ)^2
  freq : ((2*N:ℕ):ℝ)*(1/(ε*d)) ≤ 1/(k d:ℝ)^8
  smooth : 54/(μ*d) ≤ u
  cap : (1/(d:ℝ)+μ)/(ε*u) ≤ 1/((t:ℝ)^32 + D)
  thin : 4*ε+μ ≤ (q t)^8
  tree : 2680/u ≤ μ*d/100000
  mass : 2*(13400/u) < (2*ε*d)*(q t)^4*u
  screen : err d h + 2/(m d:ℝ) ≤ (q t)^4/4*u
  row : high d h ε μ ≤ (q t)^4*ε*u/100000
  edge : 2/(m d:ℝ)+μ ≤ u*q t
  frozen : (h:ℝ)*(200000/(μ*d*u)) ≤ (q t)^4/65536
  loss : 2*Triples.loss (budget N t) (k d) μ (err d h) u (m d)
    ≤ u^2*(q t)^4/16384
  payment : ice d h μ u ≤ u^2/100

variable {t q₀ D N C : ℕ} {ε μ u : ℝ}

lemma Large.one (h : Large t) : 1 ≤ (t:ℝ) := by exact_mod_cast h.tp

lemma Large.positive (h : Large t) : 0 < q t := by
  have tp := h.tp
  unfold q
  positivity

lemma Start.bill (s : Start t q₀ D ε) : 0 < price t D ε := by
  have tp := s.tp
  have ep := s.ep
  unfold price
  positivity

lemma Start.pos (s : Start t q₀ D ε) : 0 < beta t D ε := by
  have bp := s.bill
  unfold beta
  positivity

theorem eventually_large : ∀ᶠ t : ℕ in atTop, Large t := by
  obtain ⟨a,h⟩ := eventually_atTop.1 eventually_ready
  have g : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have high := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp g)).eventually
    (eventually_ge_atTop (1000000000:ℝ))
  filter_upwards [g.eventually (eventually_ge_atTop a),g.eventually (eventually_ge_atTop 100),
    high,eventually_ge_atTop 1] with t low big b1 tp
  refine ⟨tp,fun x m => h x (low.trans m),one_div_le_one_div_of_le (by norm_num) b1,?_⟩
  apply one_div_le_one_div_of_le (by norm_num)
  exact big.trans (le_self_pow₀ (by linarith only [big]) (by decide))

end VTHam.Layers.Parameters
end
end

section
/-!
All straight steps in one table. A layer contains the two appropriate
half-columns. The endpoint data used in the final round are the actual
vertices, with labels given by the candidate edges and their layers.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Records.Pool
open VTHam.Layers Sampling
variable {K V : Type} [Fintype V] {G : SimpleGraph V} {R P : Weight V}
  {σ : V → ℝ} {d μ τ M : ℝ} {t D m u : ℕ}
  {sm : Smoothing G R P d μ} {a : Choice sm τ}
  {U : K → Finset V} {p : K → ℝ}
  (B : ∀ j, Finset ↥(arcs P (U j) σ)) (s : Sides P σ) (L : SimpleGraph V)

def network : Network V (Σ j, ↥(B j)) where
  src w := Marked.src w.2
  dst w := Marked.dst w.2
  ne w := Marked.ne s w.2
  fixed := L

def draw (x : (Σ j, ↥(B j)) → Bool) (j : K) : ↥(arcs P (U j) σ) → Bool :=
  keep (B j) fun i ↦ x ⟨j,i⟩

lemma edge (j : K) (i : ↥(B j)) :
    (graph (Marked.live (B j)) s).Adj ((network B s L).src ⟨j,i⟩)
      ((network B s L).dst ⟨j,i⟩) := Marked.edge s i

lemma inside {J : SimpleGraph V} (fixed : L ≤ J)
    (reserved : ∀ j, graph (Marked.live (B j)) s ≤ J) :
    (network B s L).Inside J :=
  ⟨fixed,fun w ↦ reserved w.1 (edge B s L _ _)⟩

lemma marked {x : (Σ j, ↥(B j)) → Bool} (j : K) {y z : V}
    (h : (graph (draw B x j) s).Adj y z) :
    ∃ w, (network B s L).Uses w y z ∧ x w = true := by
  change entry (draw B x j) y z = 1 at h
  by_contra bad
  have no (i : ↥(arcs P (U j) σ))
      (e : (y = i.val.1 ∧ z = i.val.2) ∨ (y = i.val.2 ∧ z = i.val.1)) :
      kept (draw B x j) i = 0 := by
    by_cases hi : i ∈ B j
    · have hx : x ⟨j,⟨i,hi⟩⟩ ≠ true := fun a ↦ bad ⟨⟨j,⟨i,hi⟩⟩,e,a⟩
      simp [Nine.Interface.kept,Sample.Draw.pick,draw,keep,hi,hx]
    · simp [Nine.Interface.kept,Sample.Draw.pick,draw,keep,hi]
  have yz : oriented (draw B x j) y z = 0 := by
    by_cases v : (y,z) ∈ arcs P (U j) σ
    · simpa only [oriented,dite_eq_left v] using no ⟨(y,z),v⟩ (.inl ⟨rfl,rfl⟩)
    · simp [oriented,v]
  have zy : oriented (draw B x j) z y = 0 := by
    by_cases v : (z,y) ∈ arcs P (U j) σ
    · simpa only [oriented,dite_eq_left v] using no ⟨(z,y),v⟩ (.inr ⟨rfl,rfl⟩)
    · simp [oriented,v]
  simp [entry,yz,zy] at h

end VTHam.Records.Pool
end
end

section
/-!
The choices made before packing the ordinary cycles and gates.
All estimates below hold simultaneously for every later test set.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Records.Pool
open VTHam.Layers Sampling
variable {K V : Type} [Fintype V] {G : SimpleGraph V} {R P : Weight V}
  {σ : V → ℝ} {d μ τ M : ℝ} {t D m u : ℕ}
  {sm : Smoothing G R P d μ} {a : Choice sm τ}
  {U : K → Finset V} {p : K → ℝ}
  (B : ∀ j, Finset ↥(arcs P (U j) σ))

structure Prepared (a : Choice sm τ) (U : K → Finset V) (σ : V → ℝ)
    (p : K → ℝ) (t m : ℕ) (B : ∀ j, Finset ↥(arcs P (U j) σ)) : Prop where
  ready : Ready (t : ℝ)
  twice : Multiplicity (fun j ↦ (↑(U j) : Set V)) 2
  cal : ∀ j, Calibrated P σ (U j) (p j)
  rate : ∀ j, τ ≤ p j
  small : quarter (t : ℝ)*15265 ≤ 1/8
  defer : ∀ j, (a.frame (U j) σ).Deferred (Choice.base P (U j) σ (p j)) t (B j)
  degree : ∀ j x, (Marked.incident (B j) x).ncard ≤ 2*t^32
  internal : ∀ j (Z : Set V), Z.ncard ≤ m →
    (Marked.internal (B j) Z).ncard ≤ 16000*t^24*(Z ∩ ↑(U j)).ncard

structure Conditions (a : Choice sm τ) (U : K → Finset V) (σ : V → ℝ)
    (p : K → ℝ) (t m : ℕ) (M : ℝ) : Prop where
  enough : 1 ≤ t
  ready : ∀ k : ℝ, t ≤ k → Ready k
  small : quarter (t : ℝ)*15265 ≤ 1/8
  first : quarter ((t : ℝ)^32)*15265 ≤ 1/8
  tiny : quarter ((t : ℝ)^32)*162 ≤ 1/100
  twice : Multiplicity (fun j ↦ (↑(U j) : Set V)) 2
  cal : ∀ j, Calibrated P σ (U j) (p j)
  rate : ∀ j, τ ≤ p j
  cap : ∀ j, (1/d+μ)/(p j) ≤ 1/(t : ℝ)^32
  rows : ∀ j v, v ∈ U j → |P.mass v (U j)-p j| ≤ (1/(t : ℝ)^8)*p j
  thin : ∀ j, Small.Sparse P (U j) (p j) (1/(t : ℝ)^8) M
  room : ∀ j, 2*(m : ℝ) < M*(1/(t : ℝ)^8)^4*p j

theorem prepare (h : Conditions a U σ p t m M) :
    ∃ B, Prepared a U σ p t m B := by
  have one (j) := (a.frame (U j) σ).defer h.ready (Choice.base P (U j) σ (p j))
    (Choice.base_nn _ _ _ (h.cal j).pos)
    (fun i ↦ (div_le_div_of_nonneg_right (sm.cap i.val.1 i.val.2) (h.cal j).pos.le).trans (h.cap j))
  choose B hb using one
  have sample (j) := Marked.deferred (h.cal j) a (h.ready _ le_rfl).pos
    (h.rate j) h.first (hb j)
  refine ⟨B,h.ready _ le_rfl,h.twice,h.cal,h.rate,h.small,hb,?_,?_⟩
  · exact fun j x ↦ Marked.degree_bound (sample j) h.tiny x
  · intro j Z small
    have lo : 2*(Z.ncard : ℝ) ≤ 2*(m : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) (by norm_num)
    exact Marked.sparse_bound (sample j) h.enough rfl (h.rows j) (h.thin j) Z
      (lo.trans_lt (h.room j))

end VTHam.Records.Pool
end
end

section
/-!
Instantiation of the simultaneous requests on the physical boards.
The permutation alphabet has exactly the size prescribed by Board.
Separate shores may both use marker zero. Reflected shores use the
two different values of Fin 2.
-/

namespace VTHam.Widths
noncomputable section

open Finset SimpleGraph VTHam.Layers VTHam.Layers.Tiling
open VT73
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : Weight V}
  {A F : Finset V} {U W : Finset (Finset V)} {e : G ≃g G} {L : ℝ}
  {ℓ b k : ℕ}

abbrev blockSize (ℓ b k : ℕ) := Fintype.card (Label ℓ b k)

lemma blockSize_pos (hℓ : 0 < ℓ) (hb : 0 < b) (hk : 1025 ≤ k) :
    0 < blockSize ℓ b k := by
  rw [blockSize, card_label]
  exact Nat.mul_pos (by omega) (denom_pos hℓ hb)

def boardBlocks (hℓ : 0 < ℓ) (hb : 0 < b) (hk : 1025 ≤ k)
    (B : Board G P A F (blockSize ℓ b k) L U W e) (supp : Metric.OnGraph G P)
    (m : Bool → Fin b) (sep : ¬ (∀ x, e x = x) → Function.Injective m) :
    ShuffleBlocks P ℓ b k (key A e U W) (root (U ∪ W)) (polarity A) (dead U W) where
  length := hℓ
  copies := hb
  many := hk
  side := face A
  mark := m
  label := (Fintype.equivFin (Label ℓ b k)).symm ∘ badge B.pos A e U W
  balance := B.balance supp
  key_root := B.key_root
  sign_root x := by simp [polarity, B.preserves x]
  side_root x := by simp [face, B.preserves x]
  bijective x h := (Fintype.equivFin (Label ℓ b k)).symm.bijective.bijOn_univ.comp (B.bij x h)
  separate := by
    intro v w edge hv _ he
    have adj : G.Adj v w := Classical.byContradiction fun z => edge.ne' (supp v w z)
    have h : v ∈ live (U ∪ W) := not_not.mp (mt mem_compl.mpr hv)
    obtain ⟨ne,no⟩ := B.same_key_forces adj h he
    refine ⟨(Fintype.equivFin (Label ℓ b k)).symm.injective.ne ne, (sep no).ne ?_⟩
    by_cases hw : w ∈ A <;> simp [face,B.shore_left v w adj,hw]

def plainBlocks (hℓ : 0 < ℓ) (hk : 1025 ≤ k)
    (B : Board G P A F (blockSize ℓ 1 k) L U W e)
    (supp : Metric.OnGraph G P) (fix : ∀ x, e x = x) :=
  boardBlocks hℓ (by decide : 0 < 1) hk B supp (fun _ => 0)
    (fun no => (no fix).elim)

def doubleBlocks (hℓ : 0 < ℓ) (hk : 1025 ≤ k)
    (B : Board G P A F (blockSize ℓ 2 k) L U W e) (supp : Metric.OnGraph G P) :=
  boardBlocks hℓ (by decide : 0 < 2) hk B supp dual (fun _ => dual_inj)

lemma plain_live (hℓ : 0 < ℓ) (hk : 1025 ≤ k)
    (B : Board G P A F (blockSize ℓ 1 k) L U W e)
    (supp : Metric.OnGraph G P) (fix : ∀ x, e x = x)
    (x : V → Equiv.Perm (Label ℓ 1 k)) (v : V) :
    ((plainBlocks hℓ hk B supp fix).placement x).live v ↔ v ∈ live (U ∪ W) := by
  change (v ∉ dead U W ∧ _ = _) ↔ _
  simp [dead]
  intro _
  exact Subsingleton.elim _ _

lemma double_value (hℓ : 0 < ℓ) (hk : 1025 ≤ k)
    (B : Board G P A F (blockSize ℓ 2 k) L U W e)
    (supp : Metric.OnGraph G P) (x : V → Equiv.Perm (Label ℓ 2 k))
    {v : V} (hv : v ∈ A) (hv' : e v ∉ A) :
    (doubleBlocks hℓ hk B supp).value x (e v) =
      (doubleBlocks hℓ hk B supp).value x v := by
  have eq : pull A e (e v) = pull A e v := by simp [pull, hv, hv']
  simp only [ShuffleBlocks.value,doubleBlocks,boardBlocks,key,badge,Function.comp_apply,eq]

lemma dual_choice (z : Fin 2) : z = dual true ↔ z ≠ dual false := by
  change z = 1 ↔ z ≠ 0
  omega

lemma double_live (hℓ : 0 < ℓ) (hk : 1025 ≤ k)
    (B : Board G P A F (blockSize ℓ 2 k) L U W e)
    (supp : Metric.OnGraph G P) (x : V → Equiv.Perm (Label ℓ 2 k))
    {v : V} (hv : v ∈ A) (hv' : e v ∉ A)
    (on₁ : v ∈ live (U ∪ W)) (on₂ : e v ∈ live (U ∪ W)) :
    ((doubleBlocks hℓ hk B supp).placement x).live v ↔
      ¬ ((doubleBlocks hℓ hk B supp).placement x).live (e v) := by
  let S := doubleBlocks hℓ hk B supp
  have m : v ∉ dead U W := fun h => mem_compl.mp h on₁
  have n : e v ∉ dead U W := fun h => mem_compl.mp h on₂
  change (v ∉ dead U W ∧ (S.value x v).1 = dual (face A v)) ↔
    ¬ (e v ∉ dead U W ∧ (S.value x (e v)).1 = dual (face A (e v)))
  rw [and_iff_right m, and_iff_right n, double_value hℓ hk B supp x hv hv',
    show face A v = true by simp [face,hv],
    show face A (e v) = false by simp [face,hv']]
  exact dual_choice _

end
end VTHam.Widths
end

section
/-! # Reading ranks and the mixed layer requests off the physical slots -/

noncomputable section

namespace VTHam.Join.Coordinates

open Set Columns Columns.Tracks Widths
open Cancel
open scoped Classical

variable {V : Type} {ℓ : ℕ} (p : Widths.Placement ℓ V) (s : Bool)
    {σ : V → ℝ}

theorem portsOn (hℓ : 2 ≤ ℓ) : PortsOn (order p s hℓ) Subtype.val p s :=
  ⟨Subtype.val_injective,values p s,sum p s hℓ⟩

lemma both (h : 0 < ℓ) (j : Fin (steps ℓ))
    (sign : ∀ x, σ x = 1 ↔ p.side x = true) :
    Channels σ (Halves.both p h s j true) (Halves.both p h s j false)
      (Halves.left p s j) (Halves.right p s j) := by
  refine channels ?_ ?_ ?_
  · apply p.separate
    apply Block.disjoint
    intro he
    have eq := congrArg Fin.val (Block.column.inj he).2
    simp only [Fin.val_castSucc,Fin.val_succ] at eq
    omega
  · intro x
    simp only [Halves.mem,ne_eq,sign]
  · intro x
    simp only [Halves.mem,ne_eq,sign]
    cases p.side x <;> simp

lemma start (h : 0 < ℓ) (i : Fin (ℓ^2)) :
    sector p s i.castSucc (ℓ-1) = Halves.left p s (Widths.insertion h i) := by
  apply sector_eq
  have := insertion_right h i
  rw [Fin.val_succ,Nat.mul_succ] at this
  rw [Fin.val_castSucc,Fin.val_castSucc]
  omega

lemma stop (h : 0 < ℓ) (i : Fin (ℓ^2)) :
    sector p s i.succ 0 = Halves.right p s (Widths.insertion h i) := by
  apply sector_eq
  rw [insertion_right,Fin.val_succ,add_zero]

lemma rank_test (hℓ : 2 ≤ ℓ) (h : 0 < ℓ) (i : Fin (ℓ^2))
    (sign : ∀ x, σ x = 1 ↔ p.side x = true) :
    RankTest (rank p s) (2*count ℓ) σ
      (Halves.both p h s (Widths.insertion h i) true)
      (Halves.both p h s (Widths.insertion h i) false) := by
  refine (both p s h _ sign).test (i := i.val) (by unfold count; omega) ?_ ?_
  · intro x hx
    rw [← start] at hx
    exact at_right p s hℓ hx
  · intro x hx
    rw [← stop] at hx
    exact at_left p s hℓ hx

lemma inside (h : 0 < ℓ) (i : Fin (ℓ^2))
    (sign : ∀ x, σ x = 1 ↔ p.side x = true) :
    Halves.both p h s (Widths.insertion h i) true ∪
      Halves.both p h s (Widths.insertion h i) false = between p s i := by
  rw [(both p s h _ sign).covered,between,start p s h,stop p s h]

lemma terminal (h : 0 < ℓ) (sign : ∀ x, σ x = 1 ↔ p.side x = true) :
    Channels σ (Halves.both p h s (lastIndex h) true)
      (Halves.both p h s (lastIndex h) false) (final p s)
      (p.zone (Widths.column s (Fin.last (steps ℓ)))) := by
  have a := both p s h (lastIndex h) sign
  unfold Halves.right at a
  rw [lastIndex_succ] at a
  rw [final_eq p s h]
  exact a

/-- All non-port vertices of a fixed stage are drawn from one of these
regions. The statement includes frozen vertices by permitting ¬live. -/
def outside (x : V) : Prop :=
  (¬ p.live x) ∨ x ∈ p.zone (Widths.column s (Fin.last (steps ℓ))) ∨
    (∃ i, x ∈ p.zone (ordinary i)) ∨ (∃ i, x ∈ p.zone (gate i)) ∨ x ∈ p.zone (reserve ℓ)

lemma excludes {x : V} (hx : outside p s x) (j : Fin (steps ℓ)) :
    x ∉ p.zone (Widths.column s j.castSucc) := by
  intro h
  rcases hx with hn | hf | ⟨i,hi⟩ | ⟨i,hi⟩ | hr
  · exact hn h.1
  · have eq := congrArg Fin.val (unique p s hf h)
    simp only [Fin.val_last,Fin.val_castSucc] at eq
    omega
  · exact Set.disjoint_left.mp (p.separate (Block.disjoint (by intro e; cases e))) hi h
  · exact Set.disjoint_left.mp (p.separate (Block.disjoint (by intro e; cases e))) hi h
  · exact Set.disjoint_left.mp (p.separate (reserve_column s j.castSucc)) hr h

lemma meeting {B : Set V} (h : 0 < ℓ) (includePorts : boundary p s ⊆ B)
    (known : B ⊆ boundary p s ∪ {x | outside p s x}) :
    area p s ∩ B = Set.range (Subtype.val : port p s → V) :=
  common p s includePorts
    (fun _ hx no => excludes p s ((known hx).resolve_left no)) h

end VTHam.Join.Coordinates
end
end

section
/-! # Joining the final attachments of all ordinary rows -/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns Exits
open scoped Classical

variable {V I : Type*} [Fintype V]

theorem Harness.combine {K Z L N : SimpleGraph V} {B C Y X T E : Set V}
    (a : Harness K L B Y E) (b : Harness Z N C X T) (off : Disjoint B C) :
    Harness (K ⊔ Z) (L ⊔ N) (B ∪ C) (Y ∪ X) (E ∪ T) := by
  have ends := off.mono a.fixed.ends b.fixed.ends
  have eq : Y ∪ X ∪ (E ∪ T) = Y ∪ E ∪ (X ∪ T) := by ac_rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact a.fixed.combine b.fixed off
  · refine Set.disjoint_left.mpr ?_
    rintro v (h|h) (g|g)
    · exact Set.disjoint_left.mp a.apart h g
    · exact Set.disjoint_left.mp ends (.inl h) (.inr g)
    · exact Set.disjoint_left.mp ends (.inr g) (.inl h)
    · exact Set.disjoint_left.mp b.apart h g
  · have dis : Disjoint L N := SimpleGraph.disjoint_left.mpr fun _ _ e f =>
      Set.disjoint_left.mp ends (vertex_of_mass a.degree e) (vertex_of_mass b.degree f)
    funext x
    rw [eq,valency_sup dis,a.degree,b.degree,mass_union ends]
  · rintro x y (e|e)
    · exact (a.path e).mono le_sup_left
    · exact (b.path e).mono le_sup_right
  · rintro x y (e|e)
    · exact (a.crosses e).imp (fun h => ⟨.inl h.1,.inl h.2⟩)
        (fun h => ⟨.inl h.1,.inl h.2⟩)
    · exact (b.crosses e).imp (fun h => ⟨.inr h.1,.inr h.2⟩)
        (fun h => ⟨.inr h.1,.inr h.2⟩)

theorem Harness.family [Finite I] {K L : I → SimpleGraph V} {B Y E : I → Set V}
    (a : ∀ i, Harness (K i) (L i) (B i) (Y i) (E i))
    (off : Pairwise fun i j => Disjoint (B i) (B j)) :
    Harness (⨆ i, K i) (⨆ i, L i) (⋃ i, B i) (⋃ i, Y i) (⋃ i, E i) := by
  have one (s : Finset I) : Harness (⨆ i ∈ s, K i) (⨆ i ∈ s, L i)
      (⋃ i ∈ s, B i) (⋃ i ∈ s, Y i) (⋃ i ∈ s, E i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      refine ⟨?_,disjoint_empty _,?_,fun _ _ e => False.elim e,fun _ _ e => False.elim e⟩
      · rw [Set.union_empty]
        exact Segments.of_matching empty_valency
      · rw [Set.union_empty]
        exact empty_valency
    | @insert i s hi ih =>
      have dis : Disjoint (B i) (⋃ j ∈ s, B j) := by
        refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj => ?_
        exact off (fun e => hi (e.symm ▸ hj))
      simp only [Finset.set_biUnion_insert,Finset.iSup_insert]
      exact (a i).combine ih dis
  let _ := Fintype.ofFinite I
  simpa using one Finset.univ

namespace Rows

variable {G R J : SimpleGraph V} {M : ℕ} {P : PackRows V I M} (o : OrdinaryRows G P)
    {r : V → ℕ} {c : ℕ} {σ : V → ℝ} {T U D Y : Set V}

def lastUsed := ⋃ i, (o.row i).path.used
def tips := ⋃ i, (o.row i).path.tips
def lastPaths := ⨆ i, (o.row i).path.graph
def lastChords := ⨆ i, (o.row i).path.compressed

omit [Fintype V] in
lemma hits : tips o ⊆ P.area :=
  Set.iUnion_mono fun i => (o.row i).reaches.trans (P.cycles i).cover

omit [Fintype V] in
lemma partition : o.free ∪ tips o = P.covered := by
  ext x
  simp only [OrdinaryRows.free,tips,PackRows.covered,Set.mem_union,Set.mem_iUnion,← exists_or]
  exact exists_congr fun i => by rw [← Set.mem_union,Set.union_comm,covered]

omit [Fintype V] in
lemma separate (last : Pairwise fun i j => Disjoint (o.last i) (o.last j))
    (outside : Disjoint (⋃ i, o.last i) P.area) :
    Pairwise fun i j => Disjoint (o.row i).path.used (o.row j).path.used := by
  intro i j ij
  refine (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨last ij,?_⟩,
    Set.disjoint_union_right.mpr ⟨?_,P.disjoint ij⟩⟩).mono
      (o.row i).used_subset (o.row j).used_subset
  · exact outside.mono (Set.subset_iUnion _ _) (Set.subset_iUnion _ _)
  · exact (outside.mono (Set.subset_iUnion _ _) (Set.subset_iUnion _ _)).symm

theorem finalStage [Finite I] (last : Pairwise fun i j => Disjoint (o.last i) (o.last j))
    (outside : Disjoint Y P.area) (all : (⋃ i, o.last i) = Y)
    (earlier : Disjoint T P.area)
    (h : Channels σ U D T Y) (sep : Disjoint U D) (side : Cross σ G)
    (one : ∃ F, F ≤ G ⊓ J ∧ valency F = mass U)
    (two : ∃ H, H ≤ G ⊓ J ∧ valency H = mass D)
    (short : lastChords o ≤ J) (off : Disjoint R.support P.area) :
    Ready r c R ⊥ G J (T ∪ lastUsed o) T (tips o) := by
  have physicals : Harness (lastPaths o) (lastChords o) (lastUsed o) (⋃ i, o.last i) (tips o) :=
    Harness.family (fun i => physical (o.row i).path)
      (separate o last (by rw [all]; exact outside))
  rw [all] at physicals
  have sub : Y ⊆ lastUsed o := fun _ hv => physicals.fixed.ends (.inl hv)
  have inside : lastUsed o ⊆ Y ∪ P.area := by
    intro v hv
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
    exact ((o.row i).used_subset hi).imp
      (fun e => all ▸ Set.mem_iUnion.mpr ⟨i,e⟩) (fun e => Set.mem_iUnion.mpr ⟨i,e⟩)
  have meet : (T ∪ Y) ∩ lastUsed o = Y := by
    refine Set.Subset.antisymm ?_ (fun _ h => ⟨.inr h,sub h⟩)
    rintro v ⟨hv,hu⟩
    exact hv.resolve_left (fun e => Set.disjoint_left.mp
      (Set.disjoint_union_right.mpr ⟨h.apart,earlier⟩) e (inside hu))
  have a := Ready.finalStep (r := r) (c := c) (R := R) h sep side one two physicals
    (iSup_le fun i => (o.row i).path.graph_le) short meet
    (fun _ _ ht e => Set.disjoint_left.mp off e.left_mem_support (hits o ht))
  rw [Set.union_assoc,Set.union_eq_self_of_subset_left sub] at a
  exact a.weaken bot_le le_rfl

end Rows

end VTHam.Join.Cancel
end
end

section
/-!
Translate the finite-set degree and expansion conclusions of the
sampled supports into the set-valued routing and packing statements.
-/

namespace VTHam.Widths
noncomputable section

open SimpleGraph Exits VTHam.Layers
open scoped Classical

variable {V : Type} [Fintype V] {G H Γ K : SimpleGraph V}
  {Z R X : Set V} {d D M q : ℕ} {ε b p k : ℝ}

structure PackingSupport (G Γ : SimpleGraph V) (Z : Set V) (D M q : ℕ) : Prop where
  sub : Γ ≤ G
  inside : ∀ ⦃x y⦄, Γ.Adj x y → x ∈ Z
  high : ∀ x, (Γ.neighborSet x).ncard ≤ 2 * D
  expands : ∀ R ⊆ Z, NoPatch Γ R M q → Routing.Expands Γ Z R

lemma no_core (small : NoPatch Γ R M q) (S : Finset V) (sub : (↑S : Set V) ⊆ R)
    (A : Finset V) (hA : A ⊆ S) (size : A.card ≤ M) : ¬ Dense.Core Γ A (q:ℝ) := by
  rintro ⟨ha,lo⟩
  refine small (↑A : Set V) ((Finset.coe_subset.mpr hA).trans sub)
    (Finset.coe_nonempty.mpr ha) (by rw [Set.ncard_coe_finset]; exact size) ?_
  intro x hx
  have eq : Γ.neighborSet x ∩ (↑A : Set V) = (↑(A.filter (Γ.Adj x)) : Set V) := by
    ext y
    simp only [Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe, Finset.mem_filter,and_comm]
  rw [eq,Set.ncard_coe_finset]
  have lower := lo x hx
  rw [Dense.degree_on] at lower
  exact_mod_cast lower

theorem packing_support (h : Dense.Frequent G H d M ε) (ep : 0 < ε)
    (inc : Γ ≤ H) (a : Dense.Degrees Γ Z.toFinset (D:ℝ))
    (size : 1000*(q:ℝ) ≤ ε*D) : PackingSupport G Γ Z D M q := by
  have inside ⦃x y⦄ (e : Γ.Adj x y) : x ∈ Z := Set.mem_toFinset.mp (a.inside _ _ e)
  refine ⟨inc.trans h.sub,inside,fun x => ?_,?_⟩
  · exact_mod_cast a.max x
  intro R hr none S hS
  have le : S.toFinset ⊆ Z.toFinset := fun _ hv => Set.mem_toFinset.mpr (hr (hS (Set.mem_toFinset.mp hv)))
  have gap := Dense.expansion h ep inc a size le (no_core none S.toFinset
    (by rw [Set.coe_toFinset]; exact hS))
  have eq : Routing.boundary Γ Z S =
      (↑(Layers.Cross.neighbors Γ S.toFinset \ S.toFinset) : Set V) := by
    ext y
    simp only [Routing.boundary,Set.mem_ofPred_eq,Finset.mem_coe, Finset.mem_sdiff,
      Layers.Cross.neighbors, Finset.mem_filter, Finset.mem_univ,true_and,Set.mem_toFinset]
    constructor
    · rintro ⟨-,hy,hx⟩
      exact ⟨hx,hy⟩
    · rintro ⟨⟨x,hx,e⟩,hy⟩
      exact ⟨inside e.symm,hy,x,hx,e⟩
  rw [eq,Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
  exact gap

lemma expands_mono {J : SimpleGraph V} (h : Routing.Expands Γ Z R)
    (inc : Γ ≤ J) : Routing.Expands J Z R := by
  intro S hS
  refine (h S hS).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_))
  rintro y ⟨hy,hn,x,hx,e⟩
  exact ⟨hy,hn,x,hx,inc e⟩

lemma noPatch_mono {J : SimpleGraph V} (h : NoPatch J R M q)
    (inc : Γ ≤ J) : NoPatch Γ R M q := by
  intro Y sub ne small lo
  apply h Y sub ne small
  intro x hx
  exact (lo x hx).trans (Set.ncard_le_ncard fun y hy => ⟨inc hy.1,hy.2⟩)

theorem starts_of_cross {U : Finset V} (out : X ⊆ (↑U : Set V))
    (bounds : Layers.Cross.Bounds K U Z.toFinset b p k) (ratio : p = 60*b)
    (legal : K ≤ G) (off : Disjoint X Z) (support : Γ ≤ G) : Starts G Γ K X Z := by
  apply Starts.of_expansion support legal off
  intro S hS
  have sub : S.toFinset ⊆ U := fun _ hx => out (hS (Set.mem_toFinset.mp hx))
  have lo := bounds.expansion ratio sub
  have link : (↑(Layers.Cross.neighbors K S.toFinset) : Set V) ⊆
      {y | y ∈ Z ∧ ∃ x ∈ S, K.Adj x y} := by
    intro y hy
    obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨Set.mem_toFinset.mp (bounds.across _ _ (sub hx) e),x,Set.mem_toFinset.mp hx,e⟩
  rw [Set.ncard_eq_toFinset_card']
  exact lo.trans ((Set.ncard_coe_finset _).symm.le.trans (Set.ncard_le_ncard link))

end
end VTHam.Widths
end

section
/-!
# The degree threshold after fixing the layer list

It suffices that the number of frozen ambient vertices is at most μ²d.
The choice of μ depends on the fixed widths and block length, with no
dependence on the degree or the order of the graph.
-/

noncomputable section
open Finset Real Filter Topology
open scoped Classical
open VT73

namespace VTHam.Layers.Parameters
open Sampling Triples

variable {t q₀ D N C d h : ℕ} {ε μ u : ℝ}


def maxLoss (B u z : ℝ) :=
  2*((z*(9*B+288)+4*(2*z)*(4+5*B)+(16*(3*z)/u^2)*(9*B))/u^2)

structure CloseEnough (t D N : ℕ) (ε μ u : ℝ) : Prop where
  pos : 0 < μ
  small : μ ≤ 1/2
  cap : (μ+μ)/(ε*u) ≤ 1/((t:ℝ)^32+D)
  thin : 4*ε+μ ≤ (q t)^8
  screen : 3*μ ≤ (q t)^4/4*u
  row : μ+μ/ε+μ ≤ (q t)^4*ε*u/100000
  edge : 2*μ ≤ u*q t
  frozen : μ*(200000/u) ≤ (q t)^4/65536
  loss : maxLoss (budget N t) u μ ≤ u^2*(q t)^4/16384
  payment : 67*(μ*((1+8/u)*100000)+4*μ) ≤ u^2/100

lemma nearby (f : ℝ → ℝ) (b : ℝ) (c : Continuous f) (h : f 0 < b) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), f z ≤ b :=
  (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds h)

lemma Start.close (s : Start t q₀ D ε) (N : ℕ) (up : 0 < u) :
    ∃ μ, CloseEnough t D N ε μ u := by
  have ep := s.ep
  have qp := s.positive
  have tp := s.tp
  have f : ∀ᶠ z in 𝓝[>] (0:ℝ), CloseEnough t D N ε z u := by
    filter_upwards [self_mem_nhdsWithin,
      nearby id (1/2) continuous_id (by norm_num),
      nearby (fun z => (z+z)/(ε*u)) (1/((t:ℝ)^32+D)) (by fun_prop)
        (by simp <;> positivity),
      nearby (fun z => 4*ε+z) ((q t)^8) (by fun_prop) (by linarith only [s.es,ep]),
      nearby (fun z => 3*z) ((q t)^4/4*u) (by fun_prop) (by simp <;> positivity),
      nearby (fun z => z+z/ε+z) ((q t)^4*ε*u/100000) (by fun_prop) (by simp <;> positivity),
      nearby (fun z => 2*z) (u*q t) (by fun_prop) (by simp <;> positivity),
      nearby (fun z => z*(200000/u)) ((q t)^4/65536) (by fun_prop) (by simp <;> positivity),
      nearby (maxLoss (budget N t) u) (u^2*(q t)^4/16384)
        (by unfold maxLoss; fun_prop) (by simp [maxLoss]; positivity),
      nearby (fun z => 67*(z*((1+8/u)*100000)+4*z)) (u^2/100)
        (by fun_prop) (by simp <;> positivity)] with z a b c d f g i j k m
    exact ⟨a,b,c,d,f,g,i,j,k,m⟩
  exact f.exists

lemma CloseEnough.cost (z : CloseEnough t D N ε μ u) (up : 0 < u)
    (d h : ℕ)
    (quad : quarter (k d:ℝ) ≤ μ) (row : err d h ≤ 2*μ)
    (color : 2/(m d:ℝ) ≤ μ) :
    2*Triples.loss (budget N t) (k d) μ (err d h) u (m d)
        ≤ u^2*(q t)^4/16384 := by
  have bp : 0 ≤ budget N t := by unfold budget; positivity
  refine le_trans ?_ z.loss
  unfold maxLoss Triples.loss Data.driftBound
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (by norm_num)
  have a := mul_le_mul_of_nonneg_right quad (show 0 ≤ 9*budget N t + 288 by positivity)
  have b := mul_le_mul_of_nonneg_right color (show 0 ≤ 4 + 5*budget N t by positivity)
  have c := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (show 16*(err d h + 2/(m d:ℝ)) ≤ 16*(3*μ) by linarith only [color,row])
    (sq_nonneg u)) (show 0 ≤ 9*budget N t by positivity)
  linarith only [a,b,c]

structure Ranked (t N C d : ℕ) (ε μ u : ℝ) : Prop where
  dp : 1 ≤ d
  block : N ≤ d
  scale : Data.Scale (budget N t) (k d:ℝ) (d:ℝ) μ (m d)
  high_rank : 32 ≤ (k d:ℝ)
  blocks : ((2*N:ℕ):ℝ) ≤ k d
  tests : (C:ℝ) ≤ (k d:ℝ)^2
  freq : ((2*N:ℕ):ℝ)*(1/(ε*d)) ≤ 1/(k d:ℝ)^8
  smooth : 54/(μ*d) ≤ u
  tree : 2680/u ≤ μ*d/100000
  mass : 2*(13400/u) < (2*ε*d)*(q t)^4*u
  sparse : 1/(d:ℝ) ≤ μ
  quarter : Sampling.quarter (k d:ℝ) ≤ μ
  color : 2/(m d:ℝ) ≤ μ

theorem Start.rank (s : Start t q₀ D ε) (np : 0 < N) (C : ℕ)
    (up : 0 < u) (mp : 0 < μ) : ∀ᶠ d in atTop, Ranked t N C d ε μ u := by
  have ep := s.ep
  have tp := s.tp
  have qp := s.positive
  have bp : 0 < budget N t := by unfold budget L; positivity
  have g : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have r : Tendsto (fun d : ℕ => (k d:ℝ)) atTop atTop := Data.rank_grows.comp g
  have a : Tendsto (fun d : ℕ => √(√(k d:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp r)
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop N,
    g.eventually (Data.scale_eventually bp mp),r.eventually (eventually_ge_atTop 32),
    r.eventually (eventually_ge_atTop ((2*N:ℕ):ℝ)),r.eventually (eventually_ge_atTop (C:ℝ)),
    r.eventually (eventually_ge_atTop (((2*N:ℕ):ℝ)/ε)),
    g.eventually (eventually_ge_atTop (54/(μ*u))),
    g.eventually (eventually_ge_atTop (2680*100000/(u*μ))),
    g.eventually (eventually_gt_atTop (26800/(2*ε*(q t)^4*u^2))),
    g.eventually (eventually_ge_atTop (1/μ)),a.eventually (eventually_ge_atTop (1/μ)),
    r.eventually (eventually_ge_atTop (2/μ))]
      with d dp nd scale high blocks tests freq smooth tree mass sparse quarter color
  have one : 1 ≤ (k d:ℝ) := by linarith only [high]
  have kp := zero_lt_one.trans_le one
  have du : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from dp)
  have sq : (k d:ℝ) ≤ (k d:ℝ)^2 := le_self_pow₀ one (by decide)
  have grad : (k d:ℝ)^9 ≤ d := scale.growth
  refine ⟨dp,nd,scale,high,blocks,tests.trans sq,?_,?_,?_,?_,?_,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ ep).mp freq)
      (by positivity : 0 ≤ (k d:ℝ)^8)
    have h2 := mul_le_mul_of_nonneg_left grad ep.le
    field_simp
    <;> linarith only [h1,h2]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity : 0 < μ*u)).mp smooth]
  · field_simp
    <;> linarith only [(div_le_iff₀ (by positivity : 0 < u*μ)).mp tree]
  · field_simp
    <;> linarith only [(div_lt_iff₀ (by positivity : 0 < 2*ε*(q t)^4*u^2)).mp mass]
  · exact (div_le_iff₀ du).mpr (by linarith only [(div_le_iff₀ mp).mp sparse])
  · have p : 0 < √(√(k d:ℝ)) := by positivity
    exact (div_le_iff₀ p).mpr (by linarith only [(div_le_iff₀ mp).mp quarter])
  unfold m
  push_cast
  exact (div_le_iff₀ (by positivity)).mpr
    (by linarith only [(div_le_iff₀ mp).mp (color.trans sq)])

lemma Start.readyFor (s : Start t q₀ D ε) (np : 0 < N)
    (up : 0 < u) (us : u ≤ 1)
    (z : CloseEnough t D N ε μ u) (r : Ranked t N C d ε μ u)
    (h : ℕ) (few : (h:ℝ) ≤ μ^2*d) :
    Fits t D N C d h ε μ u := by
  have ep := s.ep
  have mp := z.pos
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from r.dp)
  have le : (h:ℝ) ≤ μ*d :=
    few.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mp,z.small] : μ^2 ≤ μ) dp.le)
  have spare : 2*(h:ℝ) ≤ d :=
    by linarith only [le,mul_le_mul_of_nonneg_right z.small dp.le]
  have mn : 0 < (m d:ℝ) := by
    have kp : 0 < (k d:ℝ) := r.scale.ready.toReady.pos
    unfold m
    push_cast
    positivity
  have low : 1/(k d:ℝ)^2 ≤ μ := by
    have c : 1/(m d:ℝ) ≤ μ := (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) mn.le).trans r.color
    simpa [m] using c
  have err' : err d h ≤ 2*μ := by
    have h1 : (h:ℝ)*(1/(d:ℝ)) ≤ μ := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ dp]
      exact le
    unfold err
    linarith only [low,h1]
  have pay (c : ℝ) (cn : 0 ≤ c) : (h:ℝ)*(c/(μ*d)) ≤ μ*c := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right few cn).trans_eq (by ring)
  refine ⟨mp,z.small,up,us,np,r.dp,r.block,by exact_mod_cast spare,r.scale,r.high_rank,
    r.blocks,r.tests,r.freq,r.smooth,?_,z.thin,r.tree,r.mass,?_,?_,?_,?_,
    z.cost up d h r.quarter err' r.color,?_⟩
  · exact (div_le_div_of_nonneg_right (add_le_add r.sparse le_rfl)
      (show 0 ≤ ε*u by positivity)).trans z.cap
  · linarith only [err',r.color,z.screen]
  · have h1 : (h:ℝ)*(1/(ε*d)) ≤ μ/ε := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) ep]
      linarith only [mul_le_mul_of_nonneg_right le ep.le]
    exact (add_le_add (add_le_add low h1) le_rfl).trans z.row
  · linarith only [r.color,z.edge]
  · rw [show 200000/(μ*d*u) = (200000/u)/(μ*d) by ring]
    exact (pay _ (by positivity)).trans z.frozen
  unfold ice
  linarith only [pay ((1+8/u)*100000) (by positivity),z.payment]

theorem Start.fits (s : Start t q₀ D ε) (np : 0 < N) (C : ℕ)
    (up : 0 < u) (us : u ≤ 1) :
    ∃ μ > 0, ∀ᶠ d : ℕ in atTop, ∀ h : ℕ, (h:ℝ) ≤ μ^2*d →
      Fits t D N C d h ε μ u := by
  obtain ⟨μ,z⟩ := s.close N up
  refine ⟨μ,z.pos,?_⟩
  filter_upwards [s.rank np C up z.pos] with d r
  exact s.readyFor np up us z r

end VTHam.Layers.Parameters
end
end

section
/-!
# Comparing the scalar parameter bounds with every registered width
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
open VT73

namespace VTHam.Layers.Parameters
open Sampling Triples

variable {t q₀ D N C d h : ℕ} {ε μ u : ℝ}


variable {V I J : Type} [Fintype V] [Fintype I]
  {Q : I → Type} [∀ i, Fintype (Q i)] {a : V → I}
  {p b c κ : ℝ} {D' : Finset V}

lemma Large.monotone (s : Large t) (le : (t:ℝ) ≤ κ) :
    quarter κ ≤ 1/1000000000 := by
  have x : 0 < (t:ℝ) := zero_lt_one.trans_le s.one
  exact (one_div_le_one_div_of_le (by positivity : 0 < √(√(t:ℝ)))
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt le))).trans s.small

lemma Large.q4 (s : Large t) : (q t)^4 ≤ q t :=
  pow_le_of_le_one s.positive.le (by linarith only [s.tiny]) (by decide)

lemma Large.bounded (s : Large t) : (q t)^4 ≤ 1 := by
  linarith only [s.q4,s.tiny]

lemma loss_mono {B r z : ℝ} {m : ℕ} (bn : 0 ≤ B) (rn : 0 < r)
    (zn : 0 ≤ z) (mn : 0 ≤ μ) (up : 0 < u) (le : u ≤ p) :
    Triples.loss B r μ z p m ≤ Triples.loss B r μ z u m := by
  have pp := up.trans_le le
  have qp := quarter_pos rn
  unfold Triples.loss Data.driftBound
  have sq := pow_le_pow_left₀ up.le le 2
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) sq).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) sq) (by positivity))

namespace Fits
variable (f : Fits t D N C d h ε μ u) (s : Start t q₀ D ε)
include f s

lemma high_row : err d h + μ ≤ high d h ε μ := by
  have ep := s.ep
  have dp := f.dp
  have le : ε*(d:ℝ) ≤ d := mul_le_of_le_one_left (by positivity) (by linarith only [s.cap])
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) le) (by positivity))) le_rfl

lemma row_bound : err d h + μ ≤ (q t)^4*u/100000 := by
  refine (f.high_row s).trans (f.row.trans ?_)
  have qp := s.positive
  have up := f.up
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (by linarith only [s.cap])) up.le) (by norm_num)

lemma row_small : err d h + μ ≤ u/1000 := by
  linarith only [f.row_bound s,mul_le_mul_of_nonneg_right s.bounded f.up.le,f.up]

lemma row_q (le : u ≤ p) : err d h + μ ≤ q t*p := by
  have h := mul_le_mul s.q4 le f.up.le s.positive.le
  linarith only [f.row_bound s,h,mul_pos s.positive (f.up.trans_le le)]

lemma upper (le : u ≤ p) :
    2*Triples.loss (budget N t) (k d) μ (err d h) p (m d) ≤
      u^2*(q t)^4/16384 := by
  have bn : 0 ≤ budget N t := by unfold budget; positivity
  have en : 0 ≤ err d h := by unfold err; positivity
  exact (mul_le_mul_of_nonneg_left
    (loss_mono bn f.scale.ready.toReady.pos en f.mp.le f.up le) (by norm_num)).trans f.loss

lemma cap_for (lo : ε*u ≤ p) (kp : 0 < κ) (le : κ ≤ (t:ℝ)^32+D) :
    (1/(d:ℝ)+μ)/p ≤ 1/κ := by
  have mp := f.mp
  exact (div_le_div_of_nonneg_left (by positivity) (mul_pos s.ep f.up) lo).trans
    (f.cap.trans (one_div_le_one_div_of_le kp le))

lemma ordinary_cap (le : u ≤ p) :
    (1/(d:ℝ)+μ)/p ≤ 1/(t:ℝ)^32 := by
  have tp := s.tp
  exact f.cap_for s ((mul_le_of_le_one_left f.up.le (by linarith only [s.cap])).trans le)
    (by positivity) (le_add_of_nonneg_right (by positivity))

lemma small (D' : Finset V) (eq : D'.card = h) (le : u ≤ p) :
    Small.Room D' p (budget N t) (k d) μ (err d h) (q t) (m d) d := by
  have qp := s.positive
  have up := f.up
  have mp := f.mp
  have dp := f.dp
  have sq := pow_le_pow_left₀ up.le le 2
  refine ⟨qp,by linarith only [s.tiny],by unfold err; positivity,
    f.screen.trans (mul_le_mul_of_nonneg_left le (by positivity)),?_,
    f.edge.trans (mul_le_mul_of_nonneg_right le qp.le),?_,?_⟩
  · refine (f.row_bound s).trans ?_
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ q t ^ 4 by positivity),
      mul_nonneg (show 0 ≤ q t ^ 4 by positivity) up.le]
  · rw [eq]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left le (by positivity))) (by positivity)).trans f.frozen
  exact (f.upper s le).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sq (by positivity)) (by norm_num))

theorem room (D' : Finset V) (eq : D'.card = h)
    (T : J → Window Q a) (low : ∀ j, u ≤ (T j).width) :
    Triples.Room D' T (budget N t) (k d) μ (err d h) (m d) d := by
  have up := f.up
  have qp := s.positive
  have all (j : Option J) : u ≤ (plus T j).width := by
    cases j with
    | none => exact f.us
    | some j => exact low j
  refine ⟨by unfold err; positivity,?_,?_,?_,?_,?_⟩
  · intro j
    have small := f.small s D' eq (low j)
    linarith only [small.screen,(T j).pos,mul_le_mul_of_nonneg_right s.bounded (T j).pos.le]
  · intro j
    linarith only [f.row_small s,low j,up]
  · intro j
    exact (f.small s D' eq (low j)).ice.trans (div_le_div_of_nonneg_right s.bounded (by norm_num))
  · intro j
    exact (f.small s D' eq (low j)).test.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) s.bounded) (by norm_num))
  intro j b c
  have pair : u^2 ≤ (plus T b).width * (plus T c).width :=
    (sq u).le.trans (mul_le_mul (all b) (all c) up.le (plus T b).pos.le)
  linarith only [pair,f.upper s (low j),mul_le_of_le_one_right (sq_nonneg u) s.bounded,sq_nonneg u]

omit s in
lemma frozen_price (D' : Finset V) (eq : D'.card = h) (le : u ≤ p) :
    iceRate D' d μ p ≤ u^2/100 := by
  have mp := f.mp
  have dp := f.dp
  have l := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) f.up le
  rw [iceRate,eq]
  refine le_trans ?_ f.payment
  unfold ice
  gcongr

omit s in
lemma tree_bound (le : u ≤ p) : 2680/p ≤ μ*d/100000 :=
  (div_le_div_of_nonneg_left (by norm_num) f.up le).trans f.tree

lemma threshold {M : ℕ} (low : 2*ε*d ≤ (M:ℝ)) (le : u ≤ p) :
    2*(13400/p) < (M:ℝ)*(q t)^4*p := by
  have qp := s.positive
  have up := f.up
  have ep := s.ep
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le f.mass ?_)
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) up le) (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_right low (by positivity))
    le up.le (by positivity)

end Fits
end VTHam.Layers.Parameters
end
end

section
/-!
The same set of surviving labels satisfies the forbidden-pair
conditions and the cut estimates for the perfect matchings.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Records.Pool
open VTHam.Layers Sampling
variable {K V : Type} [Fintype V] {G : SimpleGraph V} {R P : Weight V}
  {σ : V → ℝ} {d μ τ M : ℝ} {t D m u : ℕ}
  {sm : Smoothing G R P d μ} {a : Choice sm τ}
  {U : K → Finset V} {p : K → ℝ}
  {B : ∀ j, Finset ↥(arcs P (U j) σ)} (s : Sides P σ) (L : SimpleGraph V)

open Columns
variable [Fintype K]

structure Space (L : SimpleGraph V) (t D m u : ℕ) : Prop where
  pos : 0 < t
  lower : 32000 ≤ D
  large : 2 * Network.factor D ≤ t
  fixed : ∀ x, (L.neighborSet x).ncard ≤ D
  room : (5*(D*t^32))^(3*u+1)*2^u ≤ m

theorem capacity (h : Prepared a U σ p t m B) (space : Space L t D m u) :
    Capacity (network B s L) t D m u := by
  have lo := space.lower
  let N := network B s L
  refine ⟨space.pos,by omega,space.large,?_,space.fixed,?_,space.room⟩
  · intro x
    have le := Network.union_degree (N := N) (b := 2*t^32) h.twice
      (fun _ i ↦ Layers.Marked.src_mem i) (fun _ i ↦ Layers.Marked.dst_mem i) h.degree x
    apply le.trans
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro Z hz
    have le := Network.union_sparse (N := N) (b := 16000*t^24) h.twice h.internal Z hz
    apply le.trans
    rw [Nat.mul_right_comm 16000]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo)

variable {X C : Type} {J : SimpleGraph V} {F : Turns X C} {v : X → V} {l b : ℕ}

theorem draw_all (h : Prepared a U σ p t m B) (space : Space L t D m u)
    (hd : 321 ≤ l) (hb : 0 < b) (thin : F.Thin v J b) (one : Function.Injective v) :
    ∃ x, (network B s L).Avoid x (F.Near v J b l) l u ∧
      ∀ j, InternalSample a (h.cal j) t (draw B x j) := by
  have tests := (capacity s L h space).tests hd hb thin one
  obtain ⟨x,hx,ok⟩ := Network.choose (fun j ↦ ↥(arcs P (U j) σ))
    (fun j ↦ a.frame (U j) σ) (fun j ↦ Choice.base P (U j) σ (p j))
    B h.ready h.defer _ tests
  exact ⟨x,clean_avoids hx,fun j ↦ ⟨h.rate j,h.ready.pos,h.small,ok j⟩⟩

end VTHam.Records.Pool
end
end

section
/-!
Both lifts of every deleted or prescribed point are protected from
the shuffle. The reflection sends one shore to its complement.
-/
noncomputable section
open SimpleGraph Finset
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Source
open Layers Layers.Triples Layers.Tiling Widths Target

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {X S A F : Finset V} {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}

def bothCopies (F : Finset V) : Finset (V ⊕ V) :=
  F.map Function.Embedding.inl ∪ F.map Function.Embedding.inr

lemma copies_card (F : Finset V) : (bothCopies F).card ≤ 2*F.card := by
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_map,Finset.card_map,two_mul]

@[simp] lemma copied (F : Finset V) (x : V ⊕ V) :
    x ∈ bothCopies F ↔ projectSide x ∈ F := by
  cases x <;> simp [bothCopies,projectSide]

abbrev leftSide (V : Type) [Fintype V] := colorSide (Sum.isLeft : V ⊕ V → Bool) true

@[simp] lemma left_in (x : V) : Sum.inl x ∈ leftSide V := by simp [leftSide,colorSide]
@[simp] lemma right_out (x : V) : Sum.inr x ∉ leftSide V := by simp [leftSide,colorSide]

lemma reflecting (G : SimpleGraph V) :
    carry (doubleSwap G) (leftSide V) = (leftSide V)ᶜ := by
  ext x
  rw [in_carry,mem_compl]
  cases x
  · exact iff_of_false (right_out _) (not_not.mpr (left_in _))
  · exact iff_of_true (left_in _) (right_out _)

lemma stationary (G : SimpleGraph V) (F : Finset V) :
    carry (doubleSwap G) (bothCopies F) = bothCopies F := by
  ext x
  rw [in_carry,copied,copied]
  cases x <;> rfl

lemma not_adjacent (G : SimpleGraph V) (x : V ⊕ V) :
    ¬ G.bipartiteDoubleCover.Adj x (doubleSwap G x) := by
  intro e
  apply (project_double_edge G e).ne
  cases x <;> rfl


/-- These two operations have the same choice of decidable equality
as the board data. All later statements are membership statements. -/
abbrev allLive {Y : Type} [Fintype Y] (U W : Finset (Finset Y)) := live (U ∪ W)

lemma part {Y : Type} [Fintype Y] {U W : Finset (Finset Y)} {x : Y} :
    x ∈ allLive U W ↔ x ∈ live U ∨ x ∈ live W := by
  rw [allLive,Tiling.both,mem_union]

lemma dead_iff {Y : Type} [Fintype Y] {U W : Finset (Finset Y)} {x : Y} :
    x ∈ dead U W ↔ x ∉ allLive U W := mem_compl

abbrev carried {Y : Type} [Fintype Y] {J : SimpleGraph Y} (e : J ≃g J) (U : Finset (Finset Y)) :=
  U.image (carry e)

lemma in_carried {Y : Type} [Fintype Y] {J : SimpleGraph Y} (e : J ≃g J)
    (U : Finset (Finset Y)) (x : Y) :
    x ∈ live (carried e U) ↔ e.symm x ∈ live U := by
  rw [carried,carried_live,in_carry]

abbrev mirror (G : SimpleGraph V) (U : Finset (Finset (V ⊕ V))) :=
  carried (doubleSwap G) U

lemma reflected (G : SimpleGraph V) (U : Finset (Finset (V ⊕ V))) (x : V) :
    Sum.inl x ∈ allLive U (mirror G U) ↔ Sum.inr x ∈ allLive U (mirror G U) := by
  rw [part,part,mirror,in_carried,in_carried]
  exact or_comm

end VTHam.Source
end
end

section
/-! # Combining exactly ℓ² insertions with the two boundary groups -/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks
open Cancel
open scoped Classical

variable {V : Type} {ℓ : ℕ} (p : Widths.Placement ℓ V) (s : Bool)

lemma boundary_left (a : Run ℓ) : sector p s a 0 ⊆ boundary p s :=
  fun _ h => ⟨a,.inl h⟩

lemma boundary_right (a : Run ℓ) : sector p s a (ℓ-1) ⊆ boundary p s :=
  fun _ h => ⟨a,.inr h⟩

lemma inner_part (i : Fin (ℓ^2)) : between p s i ⊆ boundary p s :=
  Set.union_subset (boundary_right p s _) (boundary_left p s _)

lemma lr (h : 2 ≤ ℓ) (i j : Run ℓ) :
    Disjoint (sector p s i 0) (sector p s j (ℓ-1)) := by
  refine Set.disjoint_left.mpr ?_
  intro v a b
  have := (separated p s (by omega) (Nat.zero_le _) le_rfl a b).2
  omega

lemma ll (h : 2 ≤ ℓ) {i j : Run ℓ} (ne : i ≠ j) :
    Disjoint (sector p s i 0) (sector p s j 0) :=
  Set.disjoint_left.mpr fun _ a b => ne
    (separated p s (by omega) (Nat.zero_le _) (Nat.zero_le _) a b).1

lemma rr (h : 2 ≤ ℓ) {i j : Run ℓ} (ne : i ≠ j) :
    Disjoint (sector p s i (ℓ-1)) (sector p s j (ℓ-1)) :=
  Set.disjoint_left.mpr fun _ a b => ne (separated p s (by omega) le_rfl le_rfl a b).1

lemma front (h : 2 ≤ ℓ) (i : Fin (ℓ^2)) : Disjoint (first p s) (between p s i) :=
  Set.disjoint_union_right.mpr ⟨lr p s h _ _,ll p s h (Ne.symm (Fin.succ_ne_zero i))⟩

lemma rear (h : 2 ≤ ℓ) (i : Fin (ℓ^2)) : Disjoint (between p s i) (final p s) := by
  refine Set.disjoint_union_left.mpr ⟨rr p s h ?_,lr p s h _ _⟩
  intro e
  have he := congrArg Fin.val e
  simp only [Fin.val_castSucc,Fin.val_last] at he
  omega

lemma inner (h : 2 ≤ ℓ) : Pairwise fun i j => Disjoint (between p s i) (between p s j) := by
  intro i j ij
  exact Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr ⟨rr p s h (fun e => ij (Fin.ext (congrArg (fun x : Run ℓ => x.val) e))),
      (lr p s h _ _).symm⟩,
    Set.disjoint_union_right.mpr ⟨lr p s h _ _,ll p s h
      (fun e => ij (Fin.succ_injective _ e))⟩⟩

def extras (I Z : Set V) (W : Fin (ℓ^2) → Set V) := I ∪ (⋃ i, W i) ∪ Z

lemma avoid (h : 0 < ℓ) {A : Set V} (sub : A ⊆ {x | outside p s x}) :
    Disjoint (boundary p s) A := by
  refine Set.disjoint_left.mpr ?_
  intro x hx ha
  obtain ⟨i,hi⟩ := (mem_area p s h).mp (boundary_area p s hx)
  exact excludes p s (sub ha) i hi

lemma mix_off {A B I J U Z : Set V} (off : Disjoint U Z)
    (a : A ⊆ U) (b : B ⊆ U) (i : I ⊆ Z) (j : J ⊆ Z)
    (ab : Disjoint A B) (ij : Disjoint I J) : Disjoint (A ∪ I) (B ∪ J) :=
  Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr ⟨ab,off.mono a j⟩,
      Set.disjoint_union_right.mpr ⟨(off.mono b i).symm,ij⟩⟩

variable [Fintype V] {R A H J Z : SimpleGraph V} {I W E : Set V}
    {Y X : Fin (ℓ^2) → Set V} {P : Fin (ℓ^2) → SimpleGraph V}

theorem assemble (h : 2 ≤ ℓ)
    (start : Ready (rank p s) (2*count ℓ) R A H J (first p s ∪ I) (first p s) ∅)
    (next : ∀ i, Ready (rank p s) (2*count ℓ) R (P i) H J
      (between p s i ∪ Y i) (between p s i) (X i))
    (stop : Ready (rank p s) (2*count ℓ) R Z H J (final p s ∪ W) (final p s) E)
    (off : extras I W Y ⊆ {x | outside p s x})
    (a : Disjoint I W) (b : ∀ i, Disjoint I (Y i)) (f : ∀ i, Disjoint (Y i) W)
    (q : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    Ready (rank p s) (2*count ℓ) R (A ⊔ (⨆ i, P i) ⊔ Z) H J
      (boundary p s ∪ extras I W Y) (boundary p s) ((⋃ i, X i) ∪ E) := by
  have dis := avoid p s (by omega) off
  have p₀ : first p s ⊆ boundary p s := boundary_left p s _
  have p₁ : final p s ⊆ boundary p s := boundary_right p s _
  have i₀ : I ⊆ extras I W Y := fun _ e => .inl (.inl e)
  have i₁ : W ⊆ extras I W Y := fun _ e => .inr e
  have m (i) : Y i ⊆ extras I W Y := fun _ e => .inl (.inr (Set.mem_iUnion.mpr ⟨i,e⟩))
  have two : Pairwise fun i j => Disjoint (between p s i ∪ Y i) (between p s j ∪ Y j) :=
    fun i j ij => mix_off dis (inner_part p s i) (inner_part p s j) (m i) (m j)
      (inner p s h ij) (q ij)
  have left := Set.disjoint_iUnion_right.mpr fun i =>
    mix_off dis p₀ (inner_part p s i) i₀ (m i) (front p s h i) (b i)
  have right := Set.disjoint_iUnion_left.mpr fun i =>
    mix_off dis (inner_part p s i) p₁ (m i) i₁ (rear p s h i) (f i)
  have both := mix_off dis p₀ p₁ i₀ i₁ (lr p s h _ _) a
  have all := (start.join (Ready.family next two) left).join stop
    (Set.disjoint_union_left.mpr ⟨both,right⟩)
  have eq : first p s ∪ I ∪ (⋃ i, between p s i ∪ Y i) ∪ (final p s ∪ W) =
      boundary p s ∪ extras I W Y := by
    have parts : (⋃ i, between p s i ∪ Y i) = (⋃ i, between p s i) ∪ (⋃ i, Y i) := by
      ext x
      simp only [Set.mem_union,Set.mem_iUnion,exists_or]
    rw [← covers p s,parts,extras]
    ac_rfl
  rw [eq,covers p s,Set.empty_union] at all
  exact all

end VTHam.Join.Coordinates
end
end

section
/-!
# Receivers on the full exterior of a step

Every potential outside point is tested. After packing the rows and
gates, shrink this set without changing either support.
-/
noncomputable section

namespace VTHam.Join.Cancel
open Set SimpleGraph
open scoped Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : SimpleGraph V}
    {σ : V → ℝ} {U D : Finset V} {O O' : Set V} {M : J → SimpleGraph V} {m : J → ℕ}

def ReceiverData.restrict (a : ReceiverData G σ U D O M m) (sub : O' ⊆ O) :
    ReceiverData G σ U D O' M m :=
  { a with
    apart := a.apart.mono_right sub
    rows := fun _ h => a.rows _ (sub h) }

end VTHam.Join.Cancel

namespace VTHam.Join.Coordinates
open Set SimpleGraph Columns Cancel
open scoped Classical

variable {V J : Type} [Fintype V] [Fintype J] {ℓ : ℕ}
    {p : Widths.Placement ℓ V} {s : Bool} {i : Fin (ℓ^2)} {h : 0 < ℓ}
    {G Q H : SimpleGraph V} {σ : V → ℝ} {M : J → SimpleGraph V}
    {I T P : Set V} {w : Stage V}

abbrev channelAt (p : Widths.Placement ℓ V) (s : Bool) (h : 0 < ℓ) (i : Fin (ℓ^2)) (b : Bool) :=
  Halves.both p h s (Widths.insertion h i) b

structure Receivers (p : Widths.Placement ℓ V) (s : Bool) (h : 0 < ℓ) (i : Fin (ℓ^2))
    (G : SimpleGraph V) (σ : V → ℝ) (M : J → SimpleGraph V) where
  large : 2 ≤ ℓ
  sign : ∀ x, σ x = 1 ↔ p.side x = true
  side : Cross σ G
  actual : (⨆ j, M j) ≤ G
  pos : Finset V
  neg : Finset V
  pside : (↑pos : Set V) = channelAt p s h i true
  nside : (↑neg : Set V) = channelAt p s h i false
  d₁ : Finset V
  d₂ : Finset V
  first : ReceiverData G σ pos d₁ (p.zone (Widths.exterior s i)) M (fun _ => 11)
  second : ReceiverData G σ neg d₂ (p.zone (Widths.exterior s i)) M (fun _ => 10)

namespace Receivers
variable (a : Receivers p s h i G σ M)

lemma cover : (↑a.pos : Set V) ∪ ↑a.neg = between p s i := by
  rw [a.pside,a.nside]
  exact inside p s h i a.sign

lemma apart : Disjoint ((↑a.pos : Set V) ∪ ↑a.neg) (p.zone (Widths.exterior s i)) := by
  rw [a.cover,between_eq p s h]
  exact Set.disjoint_union_left.mpr
    ⟨(p.separate (Widths.exterior_column s s i _)).symm,
      (p.separate (Widths.exterior_column s s i _)).symm⟩

lemma separate : Disjoint (↑a.pos : Set V) (↑a.neg : Set V) := by
  rw [a.pside,a.nside]
  exact (p.apart (Widths.step_apart h s (Widths.insertion h i))).symm

def assignment (layout : Placement w I T)
    (outside : I ∪ T ∪ P ⊆ p.zone (Widths.exterior s i))
    (tips : Disjoint T I) (pairs : Disjoint P (I ∪ T))
    (all : ∀ l, w.graph l ≤ ⨆ j, M j)
    (part : Q ≤ ⨆ j, M j) (counted : valency Q = mass P) :
    Assignment (rank p s) (2*count ℓ) G σ a.pos a.neg I T P Q M where
  site := ⟨a.separate,a.apart.mono_right outside,tips,pairs⟩
  side := a.side
  test := by rw [a.pside,a.nside]; exact rank_test p s a.large h i a.sign
  stage := w
  placement := layout
  cover := all
  columns := a.actual
  q := part
  count := counted
  omit₁ := a.d₁
  omit₂ := a.d₂
  first := a.first.restrict outside
  second := a.second.restrict outside

end Receivers
end VTHam.Join.Coordinates
end
end

section
/-! # Sending the chosen fixed graph and port order to the postponed matchings -/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks
open Cancel
open scoped Classical

variable {V X C : Type} [Finite X] [Finite C] {ℓ a k u d : ℕ}
    {p : Widths.Placement ℓ V} {s : Bool}
    {R A H G J : SimpleGraph V} {B E : Set V} {v : X → V}
    {F : Turns X C} {O : (C → Bool) → SimpleGraph V}

/-- The auxiliary graph J on side A can be fixed before the gates.
If the second table has only ordinary names, J can be the complete
graph. The bound on fixed degree concerns only the compressed graph. -/
theorem weave (h : 2 ≤ ℓ)
    (fixed : Ready (rank p s) (2*count ℓ) R A H J B (boundary p s) E)
    (outer : B ⊆ boundary p s ∪ {x | outside p s x})
    (inj : Function.Injective v) (ends : Set.range v = E)
    (pairs : ∀ w x, ¬ F.ordinary (F.label x) → R.Adj (v x) (v (F.F w x)))
    (marks : ∀ w, Marked F w v (O w)) (known : ∀ w, O w ≤ J)
    (loom : Loom p s G J a k u d) (room : 3 ≤ d)
    (nums : Numbers (2*count ℓ) (ℓ-1) a k u) (thin : F.Thin v J a) :
    ∃ K, A ≤ K ∧ K ≤ H ∧
      ∃ w : Weave (port p s) F v G K (area p s ∪ B) (2*count ℓ) k,
        w.H.support = area p s := by
  obtain ⟨K,L,lo,hi,sub,⟨panel⟩⟩ := fixed
  have ports := portsOn p s h
  have meet := meeting p s (by omega) (fun _ e => panel.fixed.ends (.inl e)) outer
  have dis : Disjoint (Set.range (Subtype.val : port p s → V)) (Set.range v) := by
    rw [ports.rng,ends]
    exact panel.apart
  have fitting : board L O ≤ J := sup_le sub (sup_le (known _) (known _))
  let j : Junction (order p s h) F v Subtype.val K (board L O) B :=
    panel.toBoard inj ports.inj ends ports.rng rfl (fun _ => rfl) pairs
  exact ⟨K,lo,hi,loom.weave j ports nums thin inj meet dis fitting
    (fun x => (panel.board_degree marks inj ends x).trans room) (board_edges marks)⟩

end VTHam.Join.Coordinates
end
end

section
/-!
The common packing graph in Banks is the union of two sampled
supports on disjoint layers. In each layer its internal maximum
degree agrees with the corresponding one-support bound and its
uncovered part is expanding.
-/

namespace VTHam.Widths
noncomputable section

open SimpleGraph Exits
open scoped Classical

def packets (C : ℝ) (M : ℕ) := ⌈C * (Real.log M / 25) ^ 4⌉₊

structure PacketScale (ε : ℝ) where
  C : ℝ
  threshold : ℕ
  pos : 0 < C
  pack : ∀ {V : Type} [Fintype V] (H : SimpleGraph V) (Z : Set V) {q M : ℕ},
    threshold ≤ q → 8 ≤ M →
    (∀ x ∈ Z, (H.neighborSet x ∩ Z).ncard ≤ 2 * ⌈1000 * q / ε⌉₊) →
    ∃ P : PacketPacking H Z (packets C M), NoPatch H P.uncovered M q

theorem packet_scale {ε : ℝ} (hε : 0 < ε) : Nonempty (PacketScale ε) := by
  obtain ⟨C,n,hc,h⟩ := pack_at_scale.{0} hε
  exact ⟨C,n,hc,fun {V} _ H Z => h H Z⟩

lemma packets_pos {C : ℝ} {M : ℕ} (hc : 0 < C) (large : 8 ≤ M) :
    1 ≤ packets C M := by
  have h : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hp := Real.log_pos h
  exact Nat.ceil_pos.mpr (by positivity : 0 < C * (Real.log M / 25) ^ 4)

def switchPair {V : Type} {ℓ : ℕ} (p : Placement ℓ V) :=
  p.zone (switchLayer ℓ 0) ∪ p.zone (switchLayer ℓ 1)

lemma switches_eq (ℓ : ℕ) : switches ℓ = switchLayer ℓ 0 ∪ switchLayer ℓ 1 := by
  ext x
  rw [mem_switches, Finset.mem_union, switchLayer, switchLayer,
    Block.mem_cells, Block.mem_cells]
  constructor
  · rintro ⟨i,hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with hi' | hi' <;> subst i
    · exact .inl hi
    · exact .inr hi
  · exact fun h => h.elim (fun he => ⟨0,he⟩) (fun he => ⟨1,he⟩)

variable {V : Type} [Fintype V] {ℓ D M q : ℕ} {ε : ℝ}
  {p : Placement ℓ V} {G : SimpleGraph V} {Γ : Request ℓ → SimpleGraph V}

omit [Fintype V] in
lemma switch_zones (p : Placement ℓ V) :
    p.zone (switches ℓ) = switchPair p := by rw [switches_eq,p.zone_union]; rfl

omit [Fintype V] in
lemma switch_disjoint (p : Placement ℓ V) {i j : Fin 2} (ne : i ≠ j) :
    Disjoint (p.zone (switchLayer ℓ i)) (p.zone (switchLayer ℓ j)) :=
  p.separate (Block.disjoint (fun h => ne (Block.switches.inj h)))

lemma reserve_disjoint_allA (ℓ : ℕ) : Disjoint (reserve ℓ) (allA ℓ) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_allA.mp hy
  exact Finset.disjoint_left.mp (reserve_ordinary (.inl i)) hx (Block.mem_cells.mpr hi)

omit [Fintype V] in
lemma switch_inc (hℓ : 0 < ℓ) (i : Fin 2) : Γ (switchRequest hℓ i) ≤ switchHost hℓ Γ :=
  le_iSup (fun t => Γ (switchRequest hℓ t)) i

variable (hℓ : 0 < ℓ) (F : ∀ r, PackingSupport G (Γ r) (p.layer r) D M q)

include F in
omit [Fintype V] in
lemma at_switch (i : Fin 2) :
    PackingSupport G (Γ (switchRequest hℓ i)) (p.zone (switchLayer ℓ i)) D M q := by
  rw [← switch_site hℓ p i]
  exact F _

include F in
lemma switch_high (i : Fin 2) (x : V) (hx : x ∈ p.zone (switchLayer ℓ i)) :
    ((switchHost hℓ Γ).neighborSet x).ncard ≤ 2 * D := by
  apply le_trans _ ((at_switch hℓ F i).high x)
  refine Set.ncard_le_ncard ?_
  intro y e
  obtain ⟨j,ej⟩ := iSup_adj.mp e
  have eq : i = j := Classical.byContradiction fun h =>
    Set.disjoint_left.mp (switch_disjoint p h) hx ((at_switch hℓ F j).inside ej)
  subst j
  exact ej

include F in
theorem bank (S : PacketScale ε) (hd : D ≤ ⌈1000 * q / ε⌉₊)
    (hq : S.threshold ≤ q) (hm : 8 ≤ M) (i : Fin 2) :
    ∃ P : PacketPacking (switchHost hℓ Γ) (p.zone (switchLayer ℓ i)) (packets S.C M),
      Routing.Expands (switchHost hℓ Γ) (p.zone (switchLayer ℓ i)) P.uncovered := by
  obtain ⟨P,none⟩ := S.pack (switchHost hℓ Γ) (p.zone (switchLayer ℓ i)) hq hm
    (fun x hx => (Set.ncard_inter_le_ncard_left _ _).trans
      ((switch_high hℓ F i x hx).trans (Nat.mul_le_mul_left 2 hd)))
  have inc := switch_inc (Γ := Γ) hℓ i
  have empty := noPatch_mono none inc
  have ex := (at_switch hℓ F i).expands P.uncovered (fun _ h => h.1) empty
  exact ⟨P,expands_mono ex inc⟩

include F in
theorem banks (S : PacketScale ε) (hd : D ≤ ⌈1000 * q / ε⌉₊)
    (hq : S.threshold ≤ q) (hm : 8 ≤ M) :
    Nonempty (Cuts.Banks G (switchHost hℓ Γ) (p.zone (switchLayer ℓ 0))
      (p.zone (switchLayer ℓ 1)) (packets S.C M)) := by
  obtain ⟨L,e⟩ := bank hℓ F S hd hq hm 0
  obtain ⟨R,f⟩ := bank hℓ F S hd hq hm 1
  have inc : switchHost hℓ Γ ≤ G := iSup_le fun i => (at_switch hℓ F i).sub
  exact ⟨L,R,packets_pos S.pos hm, inc,e,f,switch_disjoint p (by decide)⟩

end
end VTHam.Widths
end

section
/-!
# The ambient data before drawing any registered layer

Choose the two weights and the graph used for packing just once.
Their construction only uses the ambient bipartite graph.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Layers
open Parameters Sampling Triples

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A F : Finset V}
  {d M t q₀ D N C : ℕ} {ε μ u : ℝ}


structure World (G : SimpleGraph V) (d M t q₀ D N C : ℕ) (ε μ u : ℝ) where
  start : Start t q₀ D ε
  fit : ∀ h : ℕ, (h:ℝ) ≤ μ^2*d → Fits t D N C d h ε μ u
  conn : G.Connected
  reg : Regular G d
  minimum : Dense.Minimum G (2*ε*d) M
  R : Weight V
  P : Weight V
  W : Weight V
  sm : Smoothing G R P (d:ℝ) μ
  mix : P = Metric.mix R W sm.pos.le sm.small
  H : SimpleGraph V
  freq : Dense.Frequent G H d M ε
  Y : Weight V
  c : ℝ
  walk : Dense.Walk G H R Y d c ε

theorem world (s : Start t q₀ D ε)
    (fit : ∀ h : ℕ, (h:ℝ) ≤ μ^2*d → Fits t D N C d h ε μ u)
    (conn : G.Connected) (vt : VertexTransitive G) (reg : Regular G d)
    (low : Dense.Minimum G (2*ε*d) M) :
    Nonempty (World G d M t q₀ D N C ε μ u) := by
  letI : Nonempty V := conn.nonempty
  have f := fit 0 (by simp; positivity)
  obtain ⟨R,r⟩ := Metric.uniform_exists reg f.dp
  obtain ⟨W,_,_,sm⟩ := smoothing r vt f.mp f.ms
  obtain ⟨H,h⟩ := low.frequent s.ep vt reg
  obtain ⟨Y,c,w⟩ := h.walk r reg s.ep
  exact ⟨⟨s,fit,conn,reg,low,R,_,W,sm,rfl,H,h,Y,c,w⟩⟩

namespace World
variable (z : World G d M t q₀ D N C ε μ u)
include z

lemma base : Fits t D N C d 0 ε μ u := z.fit 0 (by simp; positivity)

lemma degree : 1 ≤ (d:ℝ) := by exact_mod_cast z.base.dp

lemma tpos : 0 < (t:ℝ) := zero_lt_one.trans_le z.start.one

lemma T_le : (t:ℝ) ≤ (t:ℝ)^32 := le_self_pow₀ z.start.one (by decide)

lemma D_le : (t:ℝ) ≤ D := Nat.cast_le.mpr z.start.larger

lemma thin : Small.Thin z.P (M:ℝ) ((q t)^4) := by
  have h := z.base.thin
  exact z.minimum.thin z.sm.uniform z.sm.pos.le z.sm.small z.mix
    (by rw [← pow_mul]; exact h)

lemma choice : Sampling.Choice z.sm u := ⟨z.base.smooth,z.base.us⟩

lemma short : ((24*N:ℕ):ℝ) ≤ (Parameters.L N t)^10 ∧
    64*(N:ℝ)*(t:ℝ)^2 ≤ (Parameters.L N t)^10 := by
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from z.base.np)
  have sq : 1 ≤ (t:ℝ)^2 := one_le_pow₀ z.start.one
  have h := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ (N:ℝ))
  have high : 1 ≤ Parameters.L N t := by unfold Parameters.L; linarith only [np,h]
  have le := le_self_pow₀ high (by decide : 10 ≠ (0:ℕ))
  refine ⟨?_,le⟩
  push_cast
  unfold Parameters.L at le ⊢
  linarith only [h,np,le]

lemma cap {p : ℝ} (le : u ≤ p) :
    (1/(d:ℝ)+μ)/p ≤ 1/(t:ℝ) :=
  (z.base.ordinary_cap z.start le).trans (one_div_le_one_div_of_le z.tpos z.T_le)

lemma sides (s : shore G A) : Sides z.P (Tiling.polarity A) := by
  refine ⟨fun x => by unfold Tiling.polarity; split <;> simp,?_⟩
  intro x y m
  have h : G.Adj x y := Classical.byContradiction fun n => m.ne' (z.sm.support x y n)
  by_cases a : y ∈ A <;> simp [Tiling.polarity,s x y h,a]

lemma spine (s : shore G A) : ∃ J, Backbone G J z.P (t:ℝ) := by
  have tiny : 322*quarter (t:ℝ) ≤ 1 := by linarith only [z.start.small]
  have mp := z.base.mp
  have cap : 1/(d:ℝ)+μ ≤ 1/(t:ℝ) := by simpa using z.cap z.base.us
  exact backbone z.sm z.conn (z.sides s) z.start.ready tiny
    (z.base.smooth.trans z.base.us) cap

lemma enough (s : shore G A) : N ≤ A.card :=
  z.base.block.trans (shore_size z.conn z.reg z.base.dp s)

theorem plain (s : shore G A) (F : Finset V) :
    ∃ U W, Tiling.Board G z.P A F N (Parameters.L N t ^ 10) U W
      (RelIso.refl G.Adj) := by
  obtain ⟨J,r⟩ := z.spine s
  exact Tiling.plain r z.tpos.le s z.sm.support z.base.np (z.enough s)
    z.short.1 z.short.2 F

theorem mirror (s : shore G A) (e : G ≃g G) (swap : carry e A = Aᶜ)
    (no : ∀ x, ¬ G.Adj x (e x)) (F : Finset V) (stable : carry e F = F) :
    ∃ U, Tiling.Board G z.P A F N (Parameters.L N t ^ 10) U (U.image (carry e)) e := by
  obtain ⟨J,r⟩ := z.spine s
  exact Tiling.mirror r z.tpos.le s z.sm.invariant z.base.np (z.enough s)
    z.short.1 z.short.2 e swap no F stable

end World
end VTHam.Layers
end
end

section
/-!
Apply the last draw to all straight matchings, then pass from
the local perfect matchings on subtypes to the row construction.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Records.Pool
open VTHam.Layers Sampling
variable {K V : Type} [Fintype V] {G : SimpleGraph V} {R P : Weight V}
  {σ : V → ℝ} {d μ τ M : ℝ} {t D m u : ℕ}
  {sm : Smoothing G R P d μ} {a : Choice sm τ}
  {U : K → Finset V} {p : K → ℝ}
  {B : ∀ j, Finset ↥(arcs P (U j) σ)} (s : Sides P σ) (L : SimpleGraph V)

open Columns Widths

theorem pairing {side : V → Bool} (flip : ∀ x y, σ x = -σ y → side x ≠ side y)
    {x : (Σ j, ↥(B j)) → Bool} {j : K} (c : Calibrated P σ (U j) (p j))
    (ok : InternalSample a c t (draw B x j)) :
    Nonempty (Pairing (↑(U j) : Set V) side (Tracks.Allowed G (network B s L) x)) := by
  refine paired ok.perfect ?_
  intro y z e
  exact ⟨flip _ _ (Choice.local_side c.sides _ e),Choice.graph_le sm c.sides _ e,
    marked B s L j e⟩

variable {ℓ : ℕ} {A X C : Type} {J : SimpleGraph V} {F : Turns X C}
    {v : X → V} {b k : ℕ} {D₀ : OrderData A} {r : A → V}
    {g : Placement ℓ V} {family : Bool} {hℓ : 0 < ℓ}

lemma twice {U : Step ℓ → Finset V}
    (eq : ∀ j, (↑(U j) : Set V) = g.layer (step hℓ family j)) :
    Multiplicity (fun j ↦ (↑(U j) : Set V)) 2 := by
  intro x
  rw [Set.ncard_eq_toFinset_card']
  convert g.counted_twice hℓ family Finset.univ x using 2
  ext j
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [eq]

theorem lay {U : Step ℓ → Finset V} {p : Step ℓ → ℝ}
    {B : ∀ j, Finset ↥(arcs P (U j) σ)}
    (h : Prepared a U σ p t m B) (space : Space L t D m u)
    (eq : ∀ j, (↑(U j) : Set V) = g.layer (step hℓ family j))
    (flip : ∀ x y, σ x = -σ y → g.side x ≠ g.side y)
    (ports : Tracks.PortsOn D₀ r g family)
    (ns : Numbers D₀.cap (ℓ-1) b k u) (thin : F.Thin v J b) (one : Function.Injective v) :
    ∃ x, (network B s L).Avoid x (F.Near v J b (ℓ-1)) (ℓ-1) u ∧
      ∃ H ≤ G, Nonempty (Straight D₀ r (network B s L) x (ℓ-1) H (Tracks.area g family)) := by
  obtain ⟨x,avoid,ok⟩ := draw_all s L h space ns.width
    ((show 0 < 161 by decide).trans_le ns.scale) thin one
  refine ⟨x,avoid,Tracks.link (hℓ := hℓ) ((show 2 ≤ 321 by decide).trans ns.width) ports ?_⟩
  intro j
  rw [← eq j]
  exact pairing s L flip (h.cal j) (ok j)

end VTHam.Records.Pool
end
end

section
/-!
The auxiliary graph to be included in the metric before packing the
gates. Its degree does not depend on the number of columns.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Records.Pool
open VTHam.Layers Sampling
variable {K V : Type} [Fintype V] {G : SimpleGraph V} {R P : Weight V}
  {σ : V → ℝ} {d μ τ M : ℝ} {t D m u : ℕ}
  {sm : Smoothing G R P d μ} {a : Choice sm τ}
  {U : K → Finset V} {p : K → ℝ}
  {B : ∀ j, Finset ↥(arcs P (U j) σ)} (s : Sides P σ) (L : SimpleGraph V)

variable [Fintype K]

def support (B : ∀ j, Finset ↥(arcs P (U j) σ)) (s : Sides P σ) : SimpleGraph V where
  Adj x y := ∃ i, (network B s ⊥).Uses i x y
  symm := ⟨fun _ _ e ↦ e.elim fun i h ↦ ⟨i,h.symm⟩⟩
  loopless := ⟨fun _ e ↦ e.elim fun _ h ↦ h.ne rfl⟩

lemma degree (h : Prepared a U σ p t m B) (x) :
    ((support B s).neighborSet x).ncard ≤ 4*t^32 := by
  let N := network B s ⊥
  have le := Network.union_degree (N := N) (b := 2*t^32) h.twice
    (fun _ i ↦ Marked.src_mem i) (fun _ i ↦ Marked.dst_mem i) h.degree x
  have sub : (support B s).neighborSet x ⊆ (fun i ↦ N.other i x) '' N.inc x := by
    rintro y ⟨i,e⟩
    exact ⟨i,e.left,e.next⟩
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (N.inc x).toFinite).trans (le.trans ?_))
  rw [Nat.mul_right_comm]

omit [Fintype K] in
lemma fits {J : SimpleGraph V} (fixed : L ≤ J) (sub : support B s ≤ J) :
    (network B s L).Inside J :=
  ⟨fixed,fun i ↦ sub (show (support B s).Adj (Marked.src i.2) (Marked.dst i.2) from
    ⟨i,.inl ⟨rfl,rfl⟩⟩)⟩

omit [Fintype K] in
lemma real (sm : Smoothing G R P d μ) : support B s ≤ G := by
  intro x y h
  obtain ⟨i,e⟩ := h
  have edge := Choice.graph_le sm s _ (Marked.edge s i.2)
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact edge.symm

end VTHam.Records.Pool
end
end

section
/-! # Physical rows and the vertices outside the straight runs -/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks Exits
open Cancel
open scoped Classical

variable {V : Type} {ℓ n : ℕ} {p : Widths.Placement ℓ V} {s : Bool}
    {G : SimpleGraph V} {P : PackRows V (Fin (Widths.rows ℓ s)) n}
    {O : OrdinaryRows G P}

abbrev lastZone (p : Widths.Placement ℓ V) (s : Bool) :=
  p.zone (Widths.column s (Fin.last (Widths.steps ℓ)))

def columns (p : Widths.Placement ℓ V) (s : Bool) :=
  ⋃ j, p.zone (Widths.column s j)

def margin (p : Widths.Placement ℓ V) :=
  {x | ¬p.live x ∨ x ∈ p.zone (Widths.reserve ℓ)}

def pad {a b : ℕ} (f : Fin a → Set V) (i : Fin b) :=
  if h : i.val < a then f ⟨i.val,h⟩ else ∅

lemma pad_union {a b : ℕ} (le : a ≤ b) (f : Fin a → Set V) :
    (⋃ i : Fin b, pad f i) = ⋃ i, f i := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,h⟩
    unfold pad at h
    split at h
    · exact ⟨_,h⟩
    · exact False.elim h
  · rintro ⟨i,hi⟩
    refine ⟨⟨i.val,i.isLt.trans_le le⟩,?_⟩
    unfold pad
    rw [dite_eq_left i.isLt]
    exact hi

lemma pad_id {a : ℕ} (f : Fin a → Set V) (i : Fin a) : pad f i = f i := by
  rw [pad,dite_eq_left i.isLt]

lemma straight_full (p : Widths.Placement ℓ V) (s : Bool) (h : 0 < ℓ) :
    area p s ∪ lastZone p s = columns p s := by
  ext x
  rw [Set.mem_union,mem_area p s h,columns,Set.mem_iUnion]
  constructor
  · rintro (⟨i,hi⟩|hx)
    · exact ⟨_,hi⟩
    · exact ⟨_,hx⟩
  · rintro ⟨i,hi⟩
    cases i using Fin.lastCases with
    | last => exact .inr hi
    | cast i => exact .inl ⟨i,hi⟩

lemma margin_out {x : V} (hx : x ∈ margin p) : outside p s x :=
  hx.elim Or.inl (fun e => .inr (.inr (.inr (.inr e))))

lemma margin_col (p : Widths.Placement ℓ V) (s : Bool) (j) :
    Disjoint (margin p) (p.zone (Widths.column s j)) := by
  refine Set.disjoint_left.mpr ?_
  rintro x (h|h) e
  · exact h e.1
  · exact Set.disjoint_left.mp (p.separate (Widths.reserve_column s j)) h e

lemma margin_ext (p : Widths.Placement ℓ V) (s : Bool) (i) :
    Disjoint (margin p) (p.zone (Widths.exterior s i)) := by
  refine Set.disjoint_left.mpr ?_
  rintro x (h|h) e
  · exact h e.1
  rcases Widths.mem_exterior.mp e.2 with a | ⟨j,_,a⟩ <;>
    rcases Widths.mem_reserve.mp h.2 with ⟨k,b⟩ | ⟨k,t,b⟩ <;> cases a.symm.trans b

lemma exterior_out {i : Fin (ℓ^2)} {x : V}
    (hx : x ∈ p.zone (Widths.exterior s i)) : outside p s x := by
  rcases Widths.mem_exterior.mp hx.2 with a|⟨j,_,a⟩
  · exact .inr (.inr (.inr (.inl ⟨i,hx.1,Widths.Block.mem_cells.mpr a⟩)))
  · exact .inr (.inr (.inl ⟨Widths.row s j,hx.1,Widths.Block.mem_cells.mpr a⟩))

structure Placed (p : Widths.Placement ℓ V) (s : Bool)
    {P : PackRows V (Fin (Widths.rows ℓ s)) n} (O : OrdinaryRows G P) : Prop where
  whereRows : ∀ i, P.layer i = p.zone (Widths.ordinary (Widths.row s i))
  whereLast : ∀ i, O.last i = p.zone (Widths.last s i)

def spareAt (O : OrdinaryRows G P) (i : Fin (Widths.rows ℓ s)) :=
  P.layer i \ (O.row i).path.used

namespace Placed

variable (a : Placed p s O)
include a

lemma last : (⋃ i, O.last i) = lastZone p s := by
  simp only [a.whereLast]
  rw [← Widths.Placement.zone_iUnion,Widths.last_union]

lemma disjoint : Pairwise fun i j => Disjoint (O.last i) (O.last j) := by
  intro i j ij
  rw [a.whereLast,a.whereLast]
  exact p.separate (Widths.last_disjoint s ij)

lemma col (j) : Disjoint (p.zone (Widths.column s j)) P.area := by
  refine Set.disjoint_iUnion_right.mpr fun i => ?_
  rw [a.whereRows]
  exact p.separate (Widths.Block.disjoint (by intro e; cases e))

lemma gate (i) : Disjoint (p.zone (Widths.gate i)) P.area := by
  refine Set.disjoint_iUnion_right.mpr fun j => ?_
  rw [a.whereRows]
  exact p.separate (Widths.Block.disjoint (by intro e; cases e))

lemma gate_off (i) : Disjoint (p.zone (Widths.gate i)) (Rows.lastUsed O) := by
  have away : Disjoint (p.zone (Widths.gate i)) (lastZone p s) :=
    p.separate (Widths.Block.disjoint (by intro e; cases e))
  refine Set.disjoint_iUnion_right.mpr fun j => ?_
  exact (Set.disjoint_union_right.mpr ⟨away,a.gate i⟩).mono_right
    ((O.row j).used_subset.trans (Set.union_subset_union
      (by rw [← a.last]; exact Set.subset_iUnion _ _) (Set.subset_iUnion _ _)))

lemma avoids : Disjoint (margin p) P.area := by
  refine Set.disjoint_iUnion_right.mpr fun j => ?_
  rw [a.whereRows]
  refine Set.disjoint_left.mpr ?_
  rintro x (h|h) e
  · exact h e.1
  · exact Set.disjoint_left.mp (p.separate (Widths.reserve_ordinary _)) h e

lemma used_parts : Rows.lastUsed O ⊆ lastZone p s ∪ P.area := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  have sub : O.last i ⊆ lastZone p s := by rw [← a.last]; exact Set.subset_iUnion _ _
  exact Set.union_subset_union sub (show P.layer i ⊆ P.area from Set.subset_iUnion _ _)
    ((O.row i).used_subset hi)

lemma last_margin : Disjoint (margin p) (Rows.lastUsed O) :=
  (Set.disjoint_union_right.mpr ⟨margin_col p s _,a.avoids⟩).mono_right a.used_parts

lemma used_out : Rows.lastUsed O ⊆ {x | outside p s x} := by
  intro x hx
  rcases a.used_parts hx with h|h
  · exact .inr (.inl h)
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    rw [a.whereRows] at hi
    exact .inr (.inr (.inl ⟨_,hi⟩))

lemma spare_off (i) : Disjoint (spareAt O i) (Rows.lastUsed O) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hu
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
  rcases (O.row j).used_subset hj with h|h
  · have sub : O.last j ⊆ lastZone p s := by rw [← a.last]; exact Set.subset_iUnion _ _
    exact Set.disjoint_left.mp (a.col _) (sub h) (Set.mem_iUnion.mpr ⟨_,hx.1⟩)
  · by_cases he : i = j
    · subst j; exact hx.2 hj
    · exact Set.disjoint_left.mp (P.disjoint he) hx.1 h

lemma partition : (⋃ i, spareAt O i) ∪ Rows.lastUsed O = P.area ∪ lastZone p s := by
  apply Set.Subset.antisymm
  · rintro x (e|e)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp e
      exact .inl (Set.mem_iUnion.mpr ⟨i,hi.1⟩)
    exact (a.used_parts e).symm
  · rintro x (e|e)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp e
      by_cases hu : x ∈ (O.row i).path.used
      · exact .inr (Set.mem_iUnion.mpr ⟨i,hu⟩)
      · exact .inl (Set.mem_iUnion.mpr ⟨i,hi,hu⟩)
    rw [← a.last] at e
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp e
    exact .inr (Set.mem_iUnion.mpr ⟨i,(O.row i).path.ends_used (.inl hi)⟩)

lemma row_inside {i : Fin (ℓ^2)} (j : Fin (Widths.rows ℓ s)) (eq : j.val = i.val) :
    P.layer j ⊆ p.zone (Widths.exterior s i) := by
  rw [a.whereRows]
  exact fun _ h => ⟨h.1,Widths.mem_exterior.mpr (.inr ⟨j,eq,Widths.Block.mem_cells.mp h.2⟩)⟩

lemma spare_inside (i : Fin (ℓ^2)) :
    pad (spareAt O) i ⊆ p.zone (Widths.exterior s i) := by
  unfold pad
  split
  next h => exact fun _ e => a.row_inside ⟨i.val,h⟩ rfl e.1
  next => exact Set.empty_subset _

lemma remotes (i : Fin (ℓ^2)) : Disjoint (pad (spareAt O) i) (Rows.lastUsed O) := by
  unfold pad
  split
  · exact a.spare_off _
  · exact empty_disjoint _

end Placed

end VTHam.Join.Coordinates
end
end

section
/-! # The support and placement checks at each insertion -/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Cancel Exits
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {ℓ n m : ℕ}
    {p : Widths.Placement ℓ V} {i : Fin (ℓ^2)} {h : 0 < ℓ} {σ : V → ℝ}
    {G J K A H Γ Δ R L : SimpleGraph V} {U X Z W S : Set V}
    {P : CyclePacking Γ J Z n} {Q : CyclePacking Δ L W m}
    {M : D → SimpleGraph V}

structure OrdinaryBill (o : Ordinary G K X P) (M : D → SimpleGraph V) where
  Y : SimpleGraph V
  O : SimpleGraph V
  last : valency Y = mass X
  ref : valency O = mass Z
  y : Y ≤ ⨆ j, M j
  z : O ≤ ⨆ j, M j
  contact : K ≤ ⨆ j, M j
  packed : Γ ≤ ⨆ j, M j

structure GateBill (q : Gate G A U Q) (M : D → SimpleGraph V) where
  H : SimpleGraph V
  ref : valency H = mass W
  e : H ≤ ⨆ j, M j
  contact : A ≤ ⨆ j, M j
  packed : Δ ≤ ⨆ j, M j

omit [Fintype V] [Fintype D] in
lemma pair_sub (q : Gate G A U Q) (inc : Δ ≤ ⨆ j, M j) : q.aPairs ≤ ⨆ j, M j :=
  fun _ _ e => inc (Q.selected_le _ e.1)

namespace Receivers

variable (a : Receivers p false h i G σ M)

theorem firstRow (o : Ordinary G K X P) (q : Gate G A U Q)
    (cost : OrdinaryBill o M) (gate : Δ ≤ ⨆ j, M j)
    (region : Z ∪ W ⊆ p.zone (Widths.exterior false i))
    (whole : valency R = mass S) (keep : q.aPairs ≤ R)
    (away : Disjoint Z S) (off : Disjoint Z W)
    (fit : a.first.supports ⊔ a.second.supports ≤ H) :
    Ready (rank p false) (2*count ℓ) R ⊥ G H
      (between p false i ∪ ((Z \ o.path.used) ∪ q.aPoints)) (between p false i)
      (o.free ∪ q.aPoints) := by
  have inside : o.unused ∪ o.free ∪ q.aPoints ⊆ p.zone (Widths.exterior false i) := by
    refine Set.Subset.trans ?_ region
    exact Set.union_subset_union (Set.union_subset o.unused_subset o.free_subset)
      (fun _ e => Q.cover e.1)
  have tips : Disjoint o.free o.unused := Set.disjoint_left.mpr fun _ e f => f.1.2 e.1
  have sep : Disjoint q.aPoints (o.unused ∪ o.free) :=
    off.symm.mono (fun _ e => Q.cover e.1) (Set.union_subset o.unused_subset o.free_subset)
  have all : ∀ l, (Rows.firstStage o cost.Y cost.O).graph l ≤ ⨆ j, M j :=
    Stage.below (Rows.firstStage o cost.Y cost.O) cost.y cost.z bot_le (o.allowed.trans (sup_le cost.contact cost.packed))
      ((P.selected_le _).trans cost.packed) bot_le bot_le
  let assigned := a.assignment (Rows.firstPlacement o cost.last cost.ref)
    inside tips sep all (pair_sub q gate) (Rows.match_degree q.a_matching)
  have good := assigned.firstTable fit whole keep (away.mono_left o.free_subset)
  change Ready _ _ R ⊥ G H ((↑a.pos : Set V) ∪ ↑a.neg ∪ (o.free ∪ q.aPoints) ∪ o.unused)
    (↑a.pos ∪ ↑a.neg) (o.free ∪ q.aPoints) at good
  rwa [Rows.first_adjust,a.cover] at good

theorem firstGate (q : Gate G A U Q) (gate : Δ ≤ ⨆ j, M j)
    (region : W ⊆ p.zone (Widths.exterior false i))
    (whole : valency R = mass S) (keep : q.aPairs ≤ R)
    (fit : a.first.supports ⊔ a.second.supports ≤ H) :
    Ready (rank p false) (2*count ℓ) R ⊥ G H
      (between p false i ∪ q.aPoints) (between p false i) q.aPoints := by
  have inside : ∅ ∪ ∅ ∪ q.aPoints ⊆ p.zone (Widths.exterior false i) := by
    rw [Set.empty_union,Set.empty_union]
    exact fun _ e => region (Q.cover e.1)
  have all : ∀ l, (vacant V).graph l ≤ ⨆ j, M j :=
    Stage.below (vacant V) bot_le bot_le bot_le bot_le bot_le bot_le bot_le
  let assigned := a.assignment (vacantPlacement V)
    inside (by simp) (by simp) all (pair_sub q gate) (Rows.match_degree q.a_matching)
  have good := assigned.firstTable fit whole keep (by simp)
  change Ready _ _ R ⊥ G H ((↑a.pos : Set V) ∪ ↑a.neg ∪ (∅ ∪ q.aPoints) ∪ ∅)
    (↑a.pos ∪ ↑a.neg) (∅ ∪ q.aPoints) at good
  simpa only [Set.empty_union,Set.union_empty,a.cover] using good

theorem secondRow (b : Receivers p true h i G σ M)
    (o : Ordinary G K X P) (q : Gate G A o.free Q)
    (cost : OrdinaryBill o M) (door : GateBill q M)
    (region : Z ∪ W ⊆ p.zone (Widths.exterior true i)) (off : Disjoint Z W) :
    Ready (rank p true) (2*count ℓ) ⊥ q.path.graph G ⊤
      (between p true i ∪ ((Z \ o.path.used) ∪ (W \ q.aPoints))) (between p true i)
      o.free := by
  have tw : q.path.tips ⊆ W := fun _ t => Q.cover (q.b_covered (.inr t))
  have inside : o.unused ∪ q.unused ∪ q.path.tips ∪ ∅ ⊆ p.zone (Widths.exterior true i) := by
    rw [Set.union_empty]
    rintro x ((e|e)|e)
    · exact region (.inl (o.unused_subset e))
    · exact region (.inr e.1.1)
    · exact region (.inr (tw e))
  have tips : Disjoint q.path.tips (o.unused ∪ q.unused) := by
    refine Set.disjoint_left.mpr ?_
    rintro x t (u|u)
    · exact Set.disjoint_left.mp off (o.unused_subset u) (tw t)
    · exact u.2 (q.path.ends_used (.inr t))
  have all : ∀ l, (Rows.secondStage o q cost.Y cost.O door.H).graph l ≤ ⨆ j, M j :=
    Stage.below (Rows.secondStage o q cost.Y cost.O door.H) cost.y cost.z door.e
      (o.allowed.trans (sup_le cost.contact cost.packed)) ((P.selected_le _).trans cost.packed)
      (q.allowed.trans (sup_le door.contact door.packed)) (pair_sub q door.packed)
  let assigned := b.assignment (Rows.secondPlacement o q cost.last cost.ref door.ref off)
    inside tips (by simp) all bot_le empty_valency
  have good := assigned.secondTable (Rows.physical q.path).flip q.path.graph_le
    (Rows.meet o q off (b.apart.mono_right region))
  change Ready _ _ ⊥ q.path.graph G ⊤
    ((↑b.pos : Set V) ∪ ↑b.neg ∪ q.path.tips ∪ (o.unused ∪ q.unused) ∪ q.path.used)
    (↑b.pos ∪ ↑b.neg) o.free at good
  rwa [Rows.second_adjust,b.cover] at good

end Receivers

end VTHam.Join.Coordinates
end
end

section
/-!
Use the actual registered reference edges in the two switch layers.
An ordinary edge is cut with its false-side endpoint going to the
first switch layer and the true-side endpoint to the second.
-/

namespace VTHam.Widths
noncomputable section
open SimpleGraph Exits
open scoped Classical

variable {V : Type} [Finite V] {ℓ : ℕ} {p : Placement ℓ V}
  {J : Request ℓ → SimpleGraph V} {G : SimpleGraph V}

namespace References

variable (R : References p J)

include R in
theorem pairing (r : Request ℓ) (sub : J r ≤ G) :
    Nonempty (Columns.Pairing (p.layer r) p.side G.Adj) := by
  let L := R.matchGraph r
  have mat : MatchingOn L (p.layer r) := R.matching r
  have ex (x : V) : ∃ y : V, x ∈ p.layer r → L.Adj x y := by
    by_cases hx : x ∈ p.layer r
    · obtain ⟨y,hy,-⟩ := mat.unique hx
      exact ⟨y, fun _ => hy⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose f hf using ex
  have closed (x : V) (hx : x ∈ p.layer r) := mat.inside (hf x hx).symm
  exact ⟨f,closed,fun x hx => mat.once (hf _ (closed x hx)) (hf x hx).symm,
    fun x hx => R.side _ (R.sub r (hf x hx)),fun x hx => sub (R.sub r (hf x hx))⟩

include R in
lemma assignment (hℓ : 0 < ℓ) (i : Fin 2) (t : Bool) :
    Nonempty (Columns.Pairing (Front.half p.side (p.zone (allA ℓ)) t ∪
      Front.half p.side (p.zone (switchLayer ℓ i)) (!t)) p.side (crossHost hℓ J).Adj) := by
  have inc : J (toSwitch hℓ i t) ≤ crossHost hℓ J :=
    le_iSup_of_le i (le_iSup_of_le t le_rfl)
  have e := R.pairing _ inc
  have eq : p.layer (toSwitch hℓ i t) = Front.half p.side (p.zone (allA ℓ)) t ∪
      Front.half p.side (p.zone (switchLayer ℓ i)) (!t) := by
    rw [toSwitch,p.layer_opposite]
    ext v
    simp only [Front.half,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq]
    cases p.side v <;> cases t <;> simp
  rw [eq] at e
  exact e

include R in
theorem arrows (hℓ : 0 < ℓ) :
    Nonempty (Front.References (crossHost hℓ J) (p.zone (allA ℓ))
      (p.zone (switchLayer ℓ 0)) (p.zone (switchLayer ℓ 1)) p.side) := by
  obtain ⟨l⟩ := R.assignment hℓ 0 false
  obtain ⟨r⟩ := R.assignment hℓ 1 true
  have dis := p.separate (reserve_disjoint_allA ℓ)
  rw [reserve_zone, switch_zones] at dis
  exact ⟨l,r, dis.symm.mono_right Set.subset_union_left⟩

end References
end
end VTHam.Widths
end

section
/-!
All logarithmic size bounds needed by the two families. The constants
depend only on the packet coefficient and the fixed port cap. The
table size does not depend on the order of the input graph.
-/

namespace VTHam.Widths
noncomputable section

open Chvatal.MakeSwitch VTHam.Exits

def gateSize (M : ℕ) := 2 * (Nat.log 2 M + 2)

def lengthFloor (C : ℝ) (L : ℕ) : ℝ := max 204 (54 * ((L:ℝ)+1) * (C+1))

structure Lengths (C : ℝ) (M L a k : ℕ) : Prop where
  names : gateSize M ≤ 2^(2*a)
  conflicts : 2*(gateSize M)^2 + 2 < k
  access : 6 * (9 * (packets C M)^2 * L) ≤ k

variable {C g : ℝ} {M a k L : ℕ}

lemma small_gates (hm : 8 ≤ M) (hg : 1 ≤ Real.log M / 25) :
    (gateSize M : ℝ) ≤ 204 * (Real.log M / 25) := by
  have hm' : (8:ℝ) ≤ M := by exact_mod_cast hm
  have l : Real.log (8*M) ≤ 2 * Real.log M := by
    rw [Real.log_mul (by norm_num) (by linarith : (M:ℝ) ≠ 0)]
    linarith [Real.log_le_log (by norm_num) hm']
  have ln : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : (Nat.log 2 M:ℝ)+1 ≤ 4 * Real.log M := calc
    _ ≤ Real.log (8*M) / Real.log 2 := binary_bound (by omega)
    _ ≤ _ := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      linarith only [l,mul_le_mul_of_nonneg_left ln
        (by linarith : 0 ≤ 4 * Real.log M)]
  rw [gateSize]
  push_cast
  linarith only [h,hg]

lemma access_room (hc : 0 < C)
    (big : lengthFloor C L ≤ Real.log M / 25) (hk : (Real.log M / 25)^10 ≤ (k:ℝ)) :
    6 * (9 * (packets C M)^2 * L) ≤ k := by
  let g := Real.log M / 25
  have hg : 204 ≤ g := (le_max_left _ _).trans big
  have hp : 1 ≤ g := by linarith
  have hg' : 54 * ((L:ℝ)+1) * (C+1) ≤ g := (le_max_right _ _).trans big
  have hi : 54 * (L:ℝ) ≤ (54 * ((L:ℝ)+1))^2 := by nlinarith [sq_nonneg (L:ℝ)]
  have hj : 54 * (L:ℝ) * (C+1)^2 ≤ g^2 := calc
    _ ≤ (54 * ((L:ℝ)+1))^2 * (C+1)^2 :=
      mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    _ = (54*((L:ℝ)+1)*(C+1))^2 := by ring
    _ ≤ g^2 := pow_le_pow_left₀ (by positivity) hg' 2
  have cap : (packets C M:ℝ) ≤ (C+1)*g^4 := calc
    _ ≤ C*g^4 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C*g^4)).le
    _ ≤ _ := by linarith only [one_le_pow₀ hp (n := 4)]
  have h : (6:ℝ) * (9 * (packets C M:ℝ)^2 * L) ≤ (k:ℝ) := calc
    _ = 54 * (L:ℝ) * (packets C M:ℝ)^2 := by ring
    _ ≤ 54 * (L:ℝ) * ((C+1)*g^4)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap 2) (by positivity)
    _ = 54 * (L:ℝ) * (C+1)^2 * g^8 := by ring
    _ ≤ g^2 * g^8 := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = g^10 := by ring
    _ ≤ _ := hk
  exact_mod_cast h

theorem length_checks (hc : 0 < C) (hm : 8 ≤ M)
    (big : lengthFloor C L ≤ Real.log M / 25) (ha : Real.log M / 25 ≤ (2:ℝ)^a)
    (hk : (Real.log M / 25)^10 ≤ (k:ℝ)) : Lengths C M L a k := by
  let g := Real.log M / 25
  have hg : 204 ≤ g := (le_max_left _ _).trans big
  have one : 1 ≤ g := by linarith
  have gp : 0 ≤ g := by linarith
  have sm : (gateSize M:ℝ) ≤ g^2 := calc
    _ ≤ 204*g := small_gates hm one
    _ ≤ g^2 := by nlinarith
  refine ⟨?_,?_,access_room hc big hk⟩
  · have bound : (gateSize M:ℝ) ≤ (2:ℝ)^(2*a) := calc
      _ ≤ ((2:ℝ)^a)^2 := sm.trans (pow_le_pow_left₀ gp ha _)
      _ = _ := by rw [← pow_mul,mul_comm]
    exact_mod_cast bound
  · have bound : (2:ℝ)*(gateSize M:ℝ)^2 + 2 < (k:ℝ) := calc
      _ ≤ 2*(g^2)^2 + 2 := by
        linarith only [pow_le_pow_left₀ (by positivity) sm 2]
      _ ≤ 4*g^4 := by linarith only [one_le_pow₀ one (n := 4)]
      _ < g^2*g^4 := mul_lt_mul_of_pos_right (by nlinarith : 4 < g^2) (by positivity)
      _ = g^6 := by ring
      _ ≤ g^10 := pow_le_pow_right₀ one (by decide)
      _ ≤ _ := hk
    exact_mod_cast bound

lemma Lengths.access_mono {n : ℕ} (r : Lengths C M L a k) (hn : n ≤ L) :
    6 * (9 * (packets C M)^2 * n) ≤ k :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)).trans r.access

lemma large_lengths (C : ℝ) (L : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 8 ≤ M ∧ lengthFloor C L ≤ Real.log M / 25 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (25 * lengthFloor C L))
  refine ⟨n+8,fun M hm => ⟨by omega,?_⟩⟩
  have le : (n:ℝ) ≤ M := by exact_mod_cast (show n ≤ M by omega)
  have r := Real.log_le_log (Real.exp_pos _) (hn.le.trans le)
  rw [Real.log_exp] at r
  linarith only [r]

end
end VTHam.Widths
end

section
/-!
# The joint choice of all layers

Every later request sees the same realized layers. The local extension
from one receiver pays simultaneously for each other registered pair
and for the frozen vertices. No choice of later matchings has been made.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Layers
open Parameters Sampling Triples

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A F : Finset V}
  {d M t q₀ D N C : ℕ} {ε μ u : ℝ}


variable {J : Type} [Fintype J] {z : World G d M t q₀ D N C ε μ u}
  {σ : V → ℝ} {U : J → Finset V} {p : J → ℝ}
open Extension


structure Receipt (z : World G d M t q₀ D N C ε μ u) (σ : V → ℝ)
    (F : Finset V) (U : J → Finset V) (p : J → ℝ) (i : J)
    (x y : V → ℝ) (a r : ℝ) : Prop where
  receiver : Receiver z.P (U i) x y (p i) a
  tested : Tested z.P σ (U i) x y (p i)
  outer : ∀ j, Upper z.P (U i) x y (U j) univ (p j) 1
  pair : ∀ j k, Upper z.P (U i) x y (U j) (U k) (p j) (p k)
  ice : frozenCost z.P F (extend (U i) x y) r ≤ (u^2/100)*(a/p i)

structure Layout (z : World G d M t q₀ D N C ε μ u) (σ : V → ℝ)
    (F : Finset V) (U : J → Finset V) (p : J → ℝ) : Prop where
  size : (F.card:ℝ) ≤ μ^2*d
  low : ∀ i, u ≤ p i
  high : ∀ i, p i ≤ 1
  dis : ∀ i, Disjoint (U i) F
  calibrated : ∀ i, Calibrated z.P σ (U i) (p i)
  rows : ∀ i, RowsOK z.P (U i) (p i) (err d F.card+μ)
  extra : ∀ i, RowsOK z.Y (U i) (p i) (1/(k d:ℝ)^2+(F.card:ℝ)*(1/(ε*d)))
  sparse : ∀ i, Small.Sparse z.P (U i) (p i) (q t) (M:ℝ)
  inspect : ∀ i x, Binary x → ∃ y a r, Receipt z σ F U p i x y a r

namespace World
variable (z : World G d M t q₀ D N C ε μ u)

theorem arrange {I Z : Type} [Fintype I] [Fintype Z] {key : V → I} {a : V → V}
    (site : Site G z.R z.P d μ (budget N t) key a σ)
    (blocks : ∀ i, (fiber key i).card ≤ 2*N)
    (deck : Deck z.P J Z key a σ F)
    (size : (F.card:ℝ) ≤ μ^2*d) (low : ∀ j, u ≤ deck.width j)
    (few : Fintype.card J ≤ C) (many : Fintype.card (J × Query J) ≤ C) :
    ∃ x : (i : I) → Deck.Trial I Z i, Layout z σ F (fun j => deck.set j x) deck.width := by
  have f := z.fit _ size
  have ep := z.start.ep
  have dp := f.dp
  have all := f.room z.start F rfl deck.layer low
  obtain ⟨color,x,c,clean,row,extra,read⟩ := realize site z.conn z.reg deck.allocate
    z.mix f.scale all f.high_rank blocks f.blocks
    ((Nat.cast_le.mpr few).trans f.tests) ((Nat.cast_le.mpr many).trans f.tests)
    z.walk.supp (by positivity) z.walk.bound f.freq
  have dis (i : J) : Disjoint (deck.set i x) F :=
    disjoint_left.mpr fun _ m => (mem_filter.mp m).2.1
  refine ⟨x,size,low,deck.cap,dis,fun i => (read i).calibrated i,?_,extra,?_,?_⟩
  · intro i
    have h := (row i).mix z.sm.pos.le z.sm.small z.W
    rw [← z.mix] at h
    exact h
  · intro i
    exact Small.sparse site z.conn z.reg c deck.allocate z.mix clean i (row i)
      (f.small z.start F rfl (low i)) z.thin
  intro i X bin
  obtain ⟨y,e,eq,r,h,b⟩ := (read i).inspect _ bin
  obtain ⟨v,ice⟩ := ice_price z.sm z.conn z.reg z.W z.mix (read i).localAvg r eq (dis i)
  refine ⟨y,e,v,r,h,fun j => b (some j) none,fun j a => b (some j) (some a),?_⟩
  exact ice.trans (mul_le_mul_of_nonneg_right (f.frozen_price F rfl (low i))
    (div_nonneg r.nonneg r.pos.le))

theorem draw {Z : Type} [Fintype Z] {U W : Finset (Finset V)} {e : G ≃g G}
    (board : Tiling.Board G z.P A F N (Parameters.L N t ^ 10) U W e)
    (deck : Deck z.P J Z (Tiling.key A e U W) (Tiling.root (U ∪ W))
      (Tiling.polarity A) (Tiling.dead U W))
    (size : ((2*(F.card+2)*N:ℕ):ℝ) ≤ μ^2*d) (low : ∀ j, u ≤ deck.width j)
    (few : Fintype.card J ≤ C) (many : Fintype.card (J × Query J) ≤ C) :
    ∃ x : (i : V) → Deck.Trial V Z i, Layout z (Tiling.polarity A)
      (Tiling.dead U W) (fun j => deck.set j x) deck.width :=
  z.arrange (board.site z.sm z.degree z.short.1) board.limit deck
    ((Nat.cast_le.mpr board.few).trans size) low few many

end World

namespace Layout
variable (L : Layout z σ F U p)
include L

lemma fits : Fits t D N C d F.card ε μ u := z.fit _ L.size

lemma pos (i : J) : 0 < p i := (L.calibrated i).pos

lemma thin (i : J) (v : V) : |z.P.mass v (U i)-p i| ≤ q t*p i :=
  (L.rows i v).trans (L.fits.row_q z.start (L.low i))

lemma nearly (i : J) (v : V) : |z.P.mass v (U i)-p i| ≤ u/1000 :=
  (L.rows i v).trans (L.fits.row_small z.start)

lemma excluded (v : V) : z.P.mass v F ≤ u/1000 := by
  have r : z.R.mass v F ≤ (F.card:ℝ)*(1/(d:ℝ)) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun w _ => z.sm.uniform.cap v w
  have h := (abs_le.mp (Dense.perturb z.R z.W z.sm.pos.le z.sm.small v F)).2
  rw [← z.mix] at h
  have low := L.fits.row_small z.start
  rw [err] at low
  linarith only [h,r,low,show 0 ≤ 1/(k d:ℝ)^2 by positivity]

lemma nonempty (i : J) : (U i).Nonempty := by
  obtain ⟨v⟩ := z.conn.nonempty
  have row := L.nearly i v
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h] at row
  simp only [Weight.mass,sum_empty,zero_sub,abs_neg,abs_of_pos (L.pos i)] at row
  linarith only [row,L.low i,L.pos i]

lemma compatible (i j : J) (rel : Disjoint (U i) (U j) ∨ p i ≤ p j) :
    Compatible z.P (U i) (p i) (U j) (p j) := by
  refine ⟨(L.pos j).le,rel,fun v => ?_⟩
  linarith only [(abs_le.mp (L.nearly j v)).2,L.low j,L.pos j]

end Layout
end VTHam.Layers
end
end

section
/-!
All candidates are fixed before the metric J and the short connections.
The perfect matchings depend on those connections. The settings at
the ordinary cycles are decided last.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Records.Pool
open VTHam.Layers Sampling
variable {K V : Type} [Fintype V] {G : SimpleGraph V} {R P : Weight V}
  {σ : V → ℝ} {d μ τ M : ℝ} {t D m u : ℕ}
  {sm : Smoothing G R P d μ} {a : Choice sm τ}
  {U : K → Finset V} {p : K → ℝ}
  {B : ∀ j, Finset ↥(arcs P (U j) σ)} (s : Sides P σ) (L : SimpleGraph V)

open Columns Widths

structure Room (t D m u : ℕ) : Prop where
  pos : 0 < t
  lower : 32000 ≤ D
  large : 2 * Network.factor D ≤ t
  room : (5*(D*t^32))^(3*u+1)*2^u ≤ m

variable {ℓ : ℕ} {g : Placement ℓ V} {family : Bool} {hℓ : 0 < ℓ}
    {U : Step ℓ → Finset V} {p : Step ℓ → ℝ}
    {B : ∀ j, Finset ↥(arcs P (U j) σ)} {b k : ℕ}

theorem loom (h : Prepared a U σ p t m B) (r : Room t D m u)
    (eq : ∀ j, (↑(U j) : Set V) = g.layer (step hℓ family j))
    (flip : ∀ x y, σ x = -σ y → g.side x ≠ g.side y)
    {J : SimpleGraph V} (sub : support B s ≤ J) :
    Loom g family G J b k u D := by
  constructor
  intro X C A _ _ F v f D₀ K L B' H ports ns thin one meet apart fix bd edges
  have space : Space L t D m u := ⟨r.pos,r.lower,r.large,bd,r.room⟩
  obtain ⟨x,avoid,H',real,⟨S⟩⟩ := lay s L h space eq flip ports ns thin one
  obtain ⟨w,long⟩ := S.choose H ns one (show L ≤ (network B s L).fixed from le_rfl)
    edges thin (fits s L fix sub) avoid
  have pos := (show 1 ≤ 161 by decide).trans (ns.scale.trans ns.low)
  exact ⟨⟨S.ports H,rfl,w,H',real,(S.physical H one meet apart).threads,
    (S.physical H one meet apart).degrees.support,b,pos,long,S.rising H⟩,S.segments.support⟩

include s in
theorem offer (h : Conditions a U σ p t m M) (r : Room t D m u)
    (eq : ∀ j, (↑(U j) : Set V) = g.layer (step hℓ family j))
    (flip : ∀ x y, σ x = -σ y → g.side x ≠ g.side y) :
    ∃ Q ≤ G, (∀ x, (Q.neighborSet x).ncard ≤ 4*t^32) ∧
      ∀ J, Q ≤ J → Loom g family G J b k u D := by
  obtain ⟨B,w⟩ := prepare h
  exact ⟨support B s,real s sm,degree s w,fun _ e ↦ loom s w r eq flip e⟩

#print axioms offer
end VTHam.Records.Pool
end
end

section
/-! # Assembling a table with its exact vertex set -/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks Exits
open Cancel
open scoped Classical

variable {V : Type} {ℓ n : ℕ} {p : Widths.Placement ℓ V} {s : Bool}
    {G : SimpleGraph V} {P : PackRows V (Fin (Widths.rows ℓ s)) n}
    {O : OrdinaryRows G P} {W X : Fin (ℓ^2) → Set V}
    {I Z : Set V} {R H J A : SimpleGraph V} {K : Fin (ℓ^2) → SimpleGraph V}

/-- The gate share is the A-points for A and their complement in
the gate layers for B. The released set is empty for A. -/
def footprint (p : Widths.Placement ℓ V) (s : Bool) (P : PackRows V (Fin (Widths.rows ℓ s)) n)
    (Z I : Set V) : Set V := boundary p s ∪ (P.area ∪ lastZone p s ∪ Z ∪ I)

def territory (p : Widths.Placement ℓ V) (s : Bool) (P : PackRows V (Fin (Widths.rows ℓ s)) n)
    (Z I : Set V) : Set V := columns p s ∪ P.area ∪ Z ∪ I

lemma full (h : 0 < ℓ) :
    area p s ∪ footprint p s P Z I = territory p s P Z I := by
  unfold footprint territory
  rw [← straight_full p s h,← Set.union_assoc,Set.union_eq_self_of_subset_right (boundary_area p s)]
  ac_rfl

lemma distribute {D : Type} (f g : D → Set V) :
    (⋃ i, f i ∪ g i) = (⋃ i, f i) ∪ ⋃ i, g i := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_union,exists_or]

lemma gateZone (p : Widths.Placement ℓ V) (s : Bool) (i) :
    p.zone (Widths.gate i) ⊆ p.zone (Widths.exterior s i) :=
  fun _ h => ⟨h.1,Widths.mem_exterior.mpr (.inl (Widths.Block.mem_cells.mp h.2))⟩

namespace Placed
variable (a : Placed p s O)
include a

lemma foot (zone : ∀ i, W i ⊆ p.zone (Widths.gate i)) (out : I ⊆ margin p) :
    footprint p s P (⋃ i, W i) I ⊆ boundary p s ∪ {x | outside p s x} := by
  rintro x (h|((h|h)|h)|h)
  · exact .inl h
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    rw [a.whereRows] at hi
    exact .inr (.inr (.inr (.inl ⟨_,hi⟩)))
  · exact .inr (.inr (.inl h))
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact .inr (.inr (.inr (.inr (.inl ⟨i,zone i hi⟩))))
  · exact .inr (margin_out (out h))

lemma complete [Fintype V] (h : 2 ≤ ℓ)
    (zone : ∀ i, W i ⊆ p.zone (Widths.gate i)) (out : I ⊆ margin p)
    (start : Ready (rank p s) (2*count ℓ) R A H J (first p s ∪ I) (first p s) ∅)
    (next : ∀ i, Ready (rank p s) (2*count ℓ) R (K i) H J
      (between p s i ∪ (pad (spareAt O) i ∪ W i)) (between p s i)
      (pad (fun j => (O.row j).free) i ∪ X i))
    (stop : Ready (rank p s) (2*count ℓ) R ⊥ H J
      (final p s ∪ Rows.lastUsed O) (final p s) (Rows.tips O)) :
    Ready (rank p s) (2*count ℓ) R (A ⊔ ⨆ i, K i) H J
      (footprint p s P (⋃ i, W i) I) (boundary p s) (P.covered ∪ ⋃ i, X i) := by
  let Y (i : Fin (ℓ^2)) := pad (spareAt O) i ∪ W i
  have inside (i) : Y i ⊆ p.zone (Widths.exterior s i) :=
    Set.union_subset (a.spare_inside i) ((zone i).trans (gateZone p s i))
  have away (i) : Disjoint (Y i) (Rows.lastUsed O) :=
    Set.disjoint_union_left.mpr ⟨a.remotes i,(a.gate_off i).mono_left (zone i)⟩
  have off : extras I (Rows.lastUsed O) Y ⊆ {x | outside p s x} := by
    rintro x ((e|e)|e)
    · exact margin_out (out e)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp e
      exact exterior_out (inside i hi)
    · exact a.used_out e
  have apart (i) : Disjoint I (Y i) := (margin_ext p s i).mono out (inside i)
  have all : Pairwise fun i j => Disjoint (Y i) (Y j) :=
    fun i j ij => (p.separate (Widths.exterior_disjoint s ij)).mono (inside i) (inside j)
  have got := assemble p s h start next stop off (a.last_margin.mono_left out) apart away all
  have le := (Widths.rows_bounds (show 0 < ℓ by omega) s).2
  have eq₁ : boundary p s ∪ extras I (Rows.lastUsed O) Y = footprint p s P (⋃ i, W i) I := by
    unfold Y extras footprint
    rw [distribute,pad_union le,← a.partition]
    ac_rfl
  have eq₂ : (⋃ i : Fin (ℓ^2), pad (fun j => (O.row j).free) i ∪ X i) ∪ Rows.tips O =
      P.covered ∪ ⋃ i, X i := by
    rw [distribute,pad_union le,← Rows.partition O,OrdinaryRows.free]
    ac_rfl
  rw [sup_bot_eq,eq₁,eq₂] at got
  exact got

end Placed

end VTHam.Join.Coordinates
end
end

section
/-!
The degrees in the original graph may be arbitrarily large compared
to all the fixed parameters. We choose the length of the coding window
to be one more than the iterated binary logarithm of M, and use powers
of two throughout. No asymptotic estimate on a logarithm has to be
rounded to an integer.
-/
noncomputable section
namespace VTHam.Scale

lemma fourth (n : ℕ) (h : 16 ≤ n) : n^4 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have small : 16*(n+1) ≤ 17*n := by omega
    have grow := Nat.pow_le_pow_left small 4
    rw [Nat.mul_pow,Nat.mul_pow] at grow
    norm_num at grow
    have le : (n+1)^4 ≤ 2*n^4 := by omega
    exact le.trans (by rw [pow_succ' 2 n]; exact Nat.mul_le_mul_left 2 ih)

lemma eighth (n a : ℕ) (hn : 16 ≤ n) (ha : 8*a ≤ n) :
    a*(n+1)^3 ≤ 2^n := by
  calc
    a*(n+1)^3 ≤ a*(2*n)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (8*a)*n^3 := by ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ ha
    _ = n^4 := by ring
    _ ≤ 2^n := fourth n hn

lemma self_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have : 0 < 2^n := by positivity
    rw [pow_succ]
    omega


lemma octave {M i : ℕ} (h : 2^(2^i) ≤ M) :
    ∃ n : ℕ, i ≤ n ∧ 2^(2^n) ≤ M ∧ M ≤ 2^(2^(n+1)) := by
  let k := Nat.log 2 M
  have two : 1 < (2:ℕ) := by decide
  have low : 2^i ≤ k := Nat.le_log_of_pow_le two h
  have p : 0 < k := lt_of_lt_of_le (by positivity) low
  have m : 0 < M := lt_of_lt_of_le (by positivity) h
  refine ⟨Nat.log 2 k,Nat.le_log_of_pow_le two low,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_log_le_self 2 p.ne')).trans
      (Nat.pow_log_le_self 2 m.ne')
  · exact (Nat.lt_pow_succ_log_self two M).le.trans (Nat.pow_le_pow_right
      (by decide) (Nat.lt_pow_succ_log_self two k))

lemma log_le {M a : ℕ} (hm : 0 < M) (h : M ≤ 2^(2^a)) :
    Real.log M / 25 ≤ (2:ℝ)^a := by
  have e : (M:ℝ) ≤ (2:ℝ)^(2^a : ℕ) := by exact_mod_cast h
  have m : (0:ℝ) < M := by exact_mod_cast hm
  have le := Real.log_le_log m e
  rw [Real.log_pow] at le
  push_cast at le
  have h₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have b := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^a)
  linarith only [le,b,show (0:ℝ) ≤ 2^a by positivity]

end VTHam.Scale
end
end

section
/-!
# All four support requests on a common layout

Ordinary and deferred supports use oriented edge indices. Packing and
cross supports are drawn inside fixed masks. Bounds on a cross support
hold simultaneously for all subsets of the entire exterior layer and
all frozen vertices.
-/
noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Layers
open Parameters Sampling Triples

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A F : Finset V}
  {d M t q₀ D N C : ℕ} {ε μ u : ℝ}


variable {J : Type} [Fintype J] {z : World G d M t q₀ D N C ε μ u}
  {σ : V → ℝ} {U : J → Finset V} {p : J → ℝ}
open Extension

open Sampling.Choice

def Ordinary (L : Layout z σ F U p) (i : J) (T : SimpleGraph V) :=
  ∃ x : ↥(arcs z.P (U i) σ) → Bool,
    InternalSample z.choice (L.calibrated i) (t:ℝ) x ∧ T = graph x (L.calibrated i).sides

structure Packing (L : Layout z σ F U p) (i : J) (T : SimpleGraph V) : Prop where
  sample : Support G z.R z.P z.H (U i) u (z.c*p i) (D:ℝ) T
  degrees : Dense.Degrees T (U i) D

structure Across (L : Layout z σ F U p) (i j : J) (T : SimpleGraph V) : Prop where
  le : p i ≤ p j
  dis : Disjoint (U i ∪ F) (U j)
  sample : Support G z.R z.P (Cross.mask dis) ((U i ∪ F) ∪ U j) u (p j) (t:ℝ) T
  bounds : Cross.Bounds T (U i ∪ F) (U j) (p i) (p j) t

def Delayed (L : Layout z σ F U p) (i : J) (B : Finset ↥(arcs z.P (U i) σ)) :=
  (z.choice.frame (U i) σ).Deferred (Choice.base z.P (U i) σ (p i)) (t:ℝ) B

namespace Layout
variable (L : Layout z σ F U p)
include L

theorem ordinary (i : J) : ∃ T, Ordinary L i T := by
  have k : quarter (t:ℝ)*15265 ≤ 1/8 := by linarith only [z.start.small]
  obtain ⟨x,h⟩ := sample_internal z.choice (L.calibrated i) (L.low i)
    z.start.ready k (z.cap (L.low i))
  exact ⟨_,x,h,rfl⟩

theorem delay (i : J) : ∃ B, Delayed L i B := by
  have pp := L.pos i
  have cap := L.fits.ordinary_cap z.start (L.low i)
  exact (z.choice.frame (U i) σ).defer z.start.ready (Choice.base z.P (U i) σ (p i))
    (base_nn _ _ _ pp) (fun a => (div_le_div_of_nonneg_right
      (z.sm.cap a.val.1 a.val.2) pp.le).trans cap)

theorem packing (i : J) : ∃ T, Packing L i T := by
  have ep := z.start.ep
  have dp := z.tpos.trans_le z.D_le
  have cp := ep.trans_le z.walk.low
  have ep' := mul_le_mul z.walk.low (L.low i) z.base.up.le cp.le
  have cap := L.fits.cap_for z.start ep' dp (le_add_of_nonneg_left (by positivity))
  have ready := fun k h => z.start.ready k (z.D_le.trans h)
  obtain ⟨T,m⟩ := sample_restricted z.choice (L.calibrated i).sides ready
    (mul_pos cp (L.pos i)) cap z.H (U i)
  have tiny := z.start.monotone z.D_le
  refine ⟨T,m,z.walk.degrees z.sm z.mix ep (L.extra i) (L.pos i) m z.base.us
    (by linarith only [tiny]) ?_⟩
  have x := mul_le_mul_of_nonneg_left (L.low i) ep.le
  have y := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right z.start.bounded ep.le) z.base.up.le
  have bound := L.fits.row
  unfold Parameters.high at bound
  linarith only [bound,x,y,mul_pos ep z.base.up]

theorem across (i j : J) (dis : Disjoint (U i) (U j)) (le : p i ≤ p j) :
    ∃ T, Across L i j T := by
  have sub : Disjoint (U i ∪ F) (U j) :=
    disjoint_union_left.mpr ⟨dis,(L.dis j).symm⟩
  obtain ⟨T,m⟩ := sample_restricted z.choice (L.calibrated j).sides z.start.ready
    (L.pos j) (z.cap (L.low j)) (Cross.mask sub) ((U i ∪ F) ∪ U j)
  have h := div_le_div_of_nonneg_right (L.low j) (by norm_num : (0:ℝ) ≤ 1000)
  refine ⟨T,le,sub,m,Cross.degrees sub m z.sm z.base.us (L.pos j) le
    (fun v => (L.nearly j v).trans h) (fun v => (L.nearly i v).trans h)
    (fun v => (L.excluded v).trans h) ?_⟩
  linarith only [z.start.small]

theorem of_controls (i : J) (x : ↥(arcs z.P (U i) σ) → Bool)
    (controls : (z.choice.frame (U i) σ).Controls (Choice.base z.P (U i) σ (p i))
      (normalized (t:ℝ) x) (quarter (t:ℝ))) :
    Ordinary L i (graph x (L.calibrated i).sides) := by
  exact ⟨x,⟨L.low i,z.tpos,by linarith only [z.start.small],controls⟩,rfl⟩

end Layout

variable {L : Layout z σ F U p} {i j : J} {T : SimpleGraph V}

namespace Ordinary
variable (h : Ordinary L i T)
include h

lemma support : Support G z.R z.P ⊤ (U i) u (p i) (t:ℝ) T := by
  obtain ⟨x,s,rfl⟩ := h
  exact s.support

lemma connected : (T.induce (U i : Set V)).Connected := by
  obtain ⟨x,s,rfl⟩ := h
  exact Incidence.connected s z.conn (L.nonempty i)

lemma perfect : ∃ m : (T.induce (U i : Set V)).Subgraph, m.IsPerfectMatching := by
  obtain ⟨x,s,rfl⟩ := h
  exact s.perfect

lemma degree (v : V) : (T.neighborSet v).ncard ≤ 2*t := by
  by_cases a : v ∈ U i
  · have r : Sampling.mass z.P ⊤ (U i) v / p i ≤ 199/100 := by
      rw [Incidence.full_mass z.sm v a]
      linarith only [(abs_le.mp ((L.calibrated i).near v a)).1]
    exact_mod_cast h.support.max_degree z.sm z.base.us (by linarith only [z.start.small]) r
  rw [Cross.no_neighbors h.support.inside v a]
  exact Nat.zero_le _

theorem tree_cut {S : Finset V} (sub : S ⊆ U i) (left : 64 ≤ S.card)
    (right : 64 ≤ (U i \ S).card) : 32*(t:ℝ) ≤ Paper.price T (sel S) := by
  obtain ⟨x,s,rfl⟩ := h
  exact Incidence.tree_cut s z.conn z.reg (L.fits.tree_bound (L.low i))
    z.start.tiny z.start.positive.le
    (L.fits.threshold z.start (by linarith only [z.minimum.size]) (L.low i))
    (fun v _ => L.thin i v) (L.sparse i) sub left right

end Ordinary

namespace Packing
variable (h : Packing L i T)
include h

lemma degree (v : V) : (T.neighborSet v).ncard ≤ 2*D := by
  exact_mod_cast h.degrees.max v

lemma expansion {S : Finset V} (sub : S ⊆ U i)
    (no : ∀ A ⊆ S, A.card ≤ M → ¬ Dense.Core T A (q₀:ℝ)) :
    S.card ≤ 2*(Cross.neighbors T S \ S).card :=
  Dense.expansion z.freq z.start.ep h.sample.allowed h.degrees z.start.density sub no

end Packing

namespace Across
variable (h : Across L i j T)
include h

lemma degree (v : V) : (T.neighborSet v).ncard ≤ 2*t := by
  exact_mod_cast h.bounds.degree v

lemma expansion (ratio : p j = 60*p i) {S : Finset V} (sub : S ⊆ U i ∪ F) :
    50*S.card ≤ (Cross.neighbors T S).card :=
  h.bounds.expansion ratio sub

end Across

namespace Delayed
variable {B : Finset ↥(arcs z.P (U i) σ)} (h : Delayed L i B)
include h

lemma sample : InternalSample z.choice (L.calibrated i) ((t:ℝ)^32) (Marked.live B) :=
  Marked.deferred _ _ z.tpos (L.low i)
    (by linarith only [z.start.monotone z.T_le]) h

lemma degree (v : V) : (Marked.incident B v).ncard ≤ 2*t^32 :=
  Marked.degree_bound h.sample (by linarith only [z.start.monotone z.T_le]) v

lemma sparse (S : Set V) (low : 2*(S.ncard:ℝ) < (M:ℝ)*(q t)^4*p i) :
    (Marked.internal B S).ncard ≤ 16000*t^24*(S ∩ (↑(U i) : Set V)).ncard :=
  Marked.sparse_bound h.sample z.start.tp rfl (fun v _ => L.thin i v) (L.sparse i) S low

end Delayed
end VTHam.Layers
end
end

section
/-!
One physical partition, shared by every later request. The larger
excluded set F also contains all unchosen frozen copies. W records
the frozen vertices which really occur in the required cycle.
-/
noncomputable section
open SimpleGraph Finset
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Source
open Layers Layers.Triples Layers.Tiling Widths Target

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {X S A F : Finset V} {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}

def testCount (J : Type) [Fintype J] := Fintype.card J + Fintype.card (J × Query J)

def requests (ℓ : ℕ) : ℕ := testCount (Request ℓ)

def groupSize (ℓ b : ℕ) := blockSize ℓ b 1025

abbrev Setting (G : SimpleGraph V) (d M t q₀ D ℓ b : ℕ) (ε μ : ℝ) :=
  World G d M t q₀ D (groupSize ℓ b) (requests ℓ) ε μ (unitWidth ℓ b)

lemma least (r : Request ℓ) (hℓ : 0 < ℓ) (hb : 0 < b) : unitWidth ℓ b ≤ r.mass b := by
  change unitWidth ℓ b ≤ (r.val.1.card:ℝ)*unitWidth ℓ b
  exact le_mul_of_one_le_left (unitWidth_pos hℓ hb).le
    (by exact_mod_cast r.property.1)

lemma basic (hℓ : 0 < ℓ) (hb : 0 < b) : unitWidth ℓ b ≤ 1 := by
  rw [unitWidth, ← one_div]
  exact div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ denom ℓ b from denom_pos hℓ hb))

variable (z : World G d M t q₀ D N C ε μ u)

structure Scene (z : World G d M t q₀ D N C ε μ u) (ℓ b : ℕ) where
  A : Finset V
  sides : shore G A
  g : Placement ℓ V
  side : g.side = face A
  F : Finset V
  active : ∀ x, g.live x → x ∉ F
  U : Request ℓ → Finset V
  sets : ∀ j, (↑(U j) : Set V) = g.layer j
  layout : Layout z (polarity A) F U (fun r ↦ r.mass b)

structure Retain {z : World G d M t q₀ D N C ε μ u} (T : Scene z ℓ b) (X S : Finset V) (H : SimpleGraph V) where
  W : Finset V
  matching : Target.Matching S H
  prescribed : S ⊆ W
  frozen : W ⊆ T.F
  balance : onSide W H T.g.side true = onSide W H T.g.side false
  all : ∀ v, v ∉ X ↔ v ∈ W ∨ T.g.live v

namespace Scene
variable {z} (T : Scene z ℓ b)

lemma sign (x) : polarity T.A x = if T.g.side x then 1 else -1 := by
  rw [T.side]
  simp [polarity,face]

lemma flip (x y) (h : polarity T.A x = -polarity T.A y) : T.g.side x ≠ T.g.side y := by
  rw [T.sign,T.sign] at h
  cases hx : T.g.side x <;> cases hy : T.g.side y <;> simp_all <;> norm_num at h

lemma cross : ProperSides G T.g.side := by
  intro x y e
  rw [T.side]
  by_cases hy : y ∈ T.A <;> simp [face,T.sides x y e,hy]

lemma nonempty (j : Request ℓ) : (T.g.layer j).Nonempty := by
  rw [← T.sets]
  exact T.layout.nonempty j

lemma inactive (j : Request ℓ) : Disjoint (T.g.layer j) (↑T.F : Set V) :=
  Set.disjoint_left.mpr fun x hx ↦ T.active x hx.1

end Scene
end VTHam.Source
end
end

section
/-! # Passing the actual row indices through every insertion -/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Exits
open Cancel
open scoped Classical

variable {V : Type} {ℓ n : ℕ} {p : Widths.Placement ℓ V} {s : Bool}
    {G : SimpleGraph V} {P : PackRows V (Fin (Widths.rows ℓ s)) n}
    {O : OrdinaryRows G P} {Q : PackRows V (Fin (ℓ^2)) n}
    {B : PackRows V (Fin (ℓ^2)) n} {o : OrdinaryRows G B} {F : GateRows o Q}

def Gates (p : Widths.Placement ℓ V) (Q : PackRows V (Fin (ℓ^2)) n) :=
  ∀ i, Q.layer i = p.zone (Widths.gate i)

namespace Gates

lemma separate (q : Gates p Q) (a : Placed p s O) : Disjoint P.area Q.area := by
  refine Set.disjoint_iUnion_right.mpr fun i => ?_
  rw [q i]
  exact (a.gate i).symm

lemma part (q : Gates p Q) (F : GateRows o Q) (i : Fin (ℓ^2)) :
    (F.row i).aPoints ⊆ p.zone (Widths.gate i) := by
  rw [← q i]
  exact fun _ h => (Q.cycles i).cover h.1

lemma assigned (q : Gates p Q) (F : GateRows o Q) (i : Fin (ℓ^2)) :
    Q.layer i \ (F.row i).aPoints ⊆ p.zone (Widths.gate i) := by
  rw [← q i]
  exact Set.sdiff_subset

lemma split (F : GateRows o Q) :
    (⋃ i, Q.layer i \ (F.row i).aPoints) = Q.area \ F.aPoints := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hx,hi⟩ := Set.mem_iUnion.mp h
    refine ⟨Set.mem_iUnion.mpr ⟨i,hx⟩,?_⟩
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    by_cases eq : i = j
    · subst j; exact hi hj
    · exact Set.disjoint_left.mp (Q.disjoint eq) hx ((Q.cycles j).cover hj.1)
  · rintro ⟨h,hx⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i,hi,fun e => hx (Set.mem_iUnion.mpr ⟨i,e⟩)⟩

end Gates

variable [Fintype V] {σ : V → ℝ} {R J : SimpleGraph V} {h : 0 < ℓ}

structure FinalData (p : Widths.Placement ℓ V) (s : Bool) (h : 0 < ℓ)
    (G J : SimpleGraph V) (σ : V → ℝ) : Prop where
  sign : ∀ x, σ x = 1 ↔ p.side x = true
  side : Cross σ G
  actual : ∀ t, ∃ M, M ≤ G ⊓ J ∧ valency M = mass (Halves.both p h s (lastIndex h) t)

lemma Placed.finalStage (a : Placed p s O) (prices : FinalData p s h G J σ)
    (short : Rows.lastChords O ≤ J) (gates : Disjoint R.support P.area) :
    Ready (rank p s) (2*count ℓ) R ⊥ G J
      (final p s ∪ Rows.lastUsed O) (final p s) (Rows.tips O) := by
  have sep := (p.apart (Widths.step_apart h s (lastIndex h))).symm
  have off : Disjoint (final p s) P.area := by rw [final_eq p s h]; exact a.col _
  exact Rows.finalStage O a.disjoint (a.col _) a.last off (terminal p s h prices.sign)
    sep prices.side (prices.actual true) (prices.actual false) short gates

variable {A : PackRows V (Fin ℓ) n} {u : OrdinaryRows G A}
    {D : Type} [Fintype D] {M : D → SimpleGraph V} {i : Fin (ℓ^2)}

/-- The only geometric choice of cases is whether there is an A row
at this index. The held pairs occur in both cases. -/
theorem firstAt (a : Placed p false u) (q : Gates p Q) (F : GateRows o Q)
    (recv : Receivers p false h i G σ M)
    (rows : ∀ hi : i.val < ℓ, OrdinaryBill (u.row ⟨i.val,hi⟩) M)
    (gate : Q.Γ i ≤ ⨆ j, M j)
    (fit : recv.first.supports ⊔ recv.second.supports ≤ J) :
    Ready (rank p false) (2*count ℓ) F.aPairs ⊥ G J
      (between p false i ∪ (pad (spareAt (s := false) u) i ∪ (F.row i).aPoints))
      (between p false i) (pad (fun j => (u.row j).free) i ∪ (F.row i).aPoints) := by
  have whole := Rows.match_degree F.a_matching
  have keep : (F.row i).aPairs ≤ F.aPairs := le_iSup (fun j => (F.row j).aPairs) i
  have sub : Q.layer i ⊆ p.zone (Widths.exterior false i) := by
    rw [q i]; exact gateZone _ _ _
  by_cases hi : i.val < ℓ
  · let j : Fin ℓ := ⟨i.val,hi⟩
    have both : A.layer j ∪ Q.layer i ⊆ p.zone (Widths.exterior false i) :=
      Set.union_subset (a.row_inside j rfl) sub
    have off : Disjoint (A.layer j) Q.area :=
      (q.separate a).mono_left (Set.subset_iUnion _ j)
    have result := recv.firstRow (u.row j) (F.row i) (rows hi) gate both whole keep
      (off.mono_right (F.a_sub.trans Q.included)) (off.mono_right (Set.subset_iUnion _ i)) fit
    unfold pad
    rw [dite_eq_left hi,dite_eq_left (show i.val < Widths.rows ℓ false from hi)]
    exact result
  · have result := recv.firstGate (F.row i) gate sub whole keep fit
    unfold pad
    rw [dite_eq_right hi,dite_eq_right (show ¬i.val < Widths.rows ℓ false from hi),Set.empty_union]
    exact result

theorem secondAt (b : Placed p true o) (q : Gates p Q) (F : GateRows o Q)
    (recv : Receivers p true h i G σ M)
    (row : OrdinaryBill (o.row i) M) (gate : GateBill (F.row i) M) :
    Ready (rank p true) (2*count ℓ) ⊥ (F.row i).path.graph G ⊤
      (between p true i ∪ (pad (spareAt (s := true) o) i ∪ (Q.layer i \ (F.row i).aPoints)))
      (between p true i) (pad (fun j => (o.row j).free) i ∪ ∅) := by
  have sub : Q.layer i ⊆ p.zone (Widths.exterior true i) := by
    rw [q i]; exact gateZone _ _ _
  have off : Disjoint (B.layer i) (Q.layer i) :=
    (q.separate b).mono (Set.subset_iUnion _ _) (Set.subset_iUnion _ _)
  have result := recv.secondRow (o.row i) (F.row i) row gate
    (Set.union_subset (b.row_inside i rfl) sub) off
  unfold pad
  rw [dite_eq_left (show i.val < Widths.rows ℓ true from i.isLt),
    dite_eq_left i.isLt,Set.union_empty]
  exact result

end VTHam.Join.Coordinates
end
end

section
/-!
Compare the largest ball used by the coding argument to M. Its
exponent is cubic in the binary window parameter. The comparison
uses only the elementary inequality n^4 ≤ 2^n for n ≥ 16.
-/
noncomputable section
namespace VTHam.Scale

def volume (D t l : ℕ) := (5*(D*t^32))^(3*l+1)*2^l

def load (cap d a : ℕ) := 4*a^3*(cap*d)

def weight (D t cap d e : ℕ) : ℕ :=
  (5*(D*t^32))*(3*(4*(cap*d))+1) + 4*(cap*d) + e

lemma bound_volume (D t cap d e a : ℕ) (ha : 0 < a) :
    volume D t (load cap d a)*e ≤ 2^(weight D t cap d e*a^3) := by
  let l := load cap d a
  let c := 5*(D*t^32)
  have h : 1 ≤ a^3 := one_le_pow₀ ha
  have hl : l = 4*(cap*d)*a^3 := by unfold l load; ring
  have exp : c*(3*l+1)+l+e ≤ weight D t cap d e*a^3 := by
    have le : 3*l+1 ≤ (3*(4*(cap*d))+1)*a^3 := by
      rw [hl,add_mul]
      ring_nf
      omega
    have q := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left c le) l)
      (Nat.le_mul_of_pos_right e h)
    apply q.trans
    rw [hl]
    unfold weight c
    exact le_of_eq (by ring)
  calc
    volume D t (load cap d a)*e ≤ (2^c)^(3*l+1)*2^l*2^e :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (self_le_two_pow c) _))
        (self_le_two_pow e)
    _ = 2^(c*(3*l+1)+l+e) := by rw [pow_add _ (_+_) e,pow_add _ _ l,pow_mul _ c]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

lemma space {p : ℝ} {e n D t cap d M : ℕ} (ep : 2 < (e:ℝ)*p)
    (hn : 16 ≤ n) (enough : 8*weight D t cap d e ≤ n) (big : 2^(2^n) ≤ M) :
    2*(volume D t (load cap d (n+1)) : ℝ) < M*p := by
  let m := volume D t (load cap d (n+1))
  have bound := (bound_volume D t cap d e (n+1) (Nat.succ_pos _)).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (eighth n _ hn enough)).trans big)
  have pos : 0 < p := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2).trans ep) (by positivity)
  have mp : 0 < M := lt_of_lt_of_le (by positivity) big
  by_cases h : m = 0
  · change 2 * (m : ℝ) < _
    rw [h]
    push_cast
    rw [mul_zero]
    positivity
  have mn : 0 < (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
  calc
    2*(m:ℝ) = m*2 := by ring
    _ < m*((e:ℝ)*p) := mul_lt_mul_of_pos_left ep mn
    _ = ((m*e:ℕ):ℝ)*p := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) pos.le

end VTHam.Scale
end
end

section
/-!
# Simultaneous choices on the common layout

All masks for ordinary, packing and ordered cross requests are chosen
before any later decisions. The final record exclusions can use any
list of layer indices satisfying the two-incidence condition.
-/
noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Layers
open Parameters Sampling Triples

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A F : Finset V}
  {d M t q₀ D N C : ℕ} {ε μ u : ℝ}


variable {J : Type} [Fintype J] {z : World G d M t q₀ D N C ε μ u}
  {σ : V → ℝ} {U : J → Finset V} {p : J → ℝ}
open Extension


structure Bundle (L : Layout z σ F U p) where
  inside : J → SimpleGraph V
  pack : J → SimpleGraph V
  cross : J → J → SimpleGraph V
  ordinary : ∀ i, Ordinary L i (inside i)
  packing : ∀ i, Packing L i (pack i)
  across : ∀ i j, Disjoint (U i) (U j) → p i ≤ p j → Across L i j (cross i j)

namespace Layout
variable (L : Layout z σ F U p)

theorem bundle : Nonempty (Bundle L) := by
  choose inside ordinary using L.ordinary
  choose pack packing using L.packing
  have pick (i j : J) : ∃ T, Disjoint (U i) (U j) → p i ≤ p j → Across L i j T := by
    by_cases ok : Disjoint (U i) (U j) ∧ p i ≤ p j
    · obtain ⟨T,h⟩ := L.across i j ok.1 ok.2
      exact ⟨T,fun _ _ => h⟩
    exact ⟨⊥,fun d e => (ok ⟨d,e⟩).elim⟩
  choose cross across using pick
  exact ⟨⟨inside,pack,cross,ordinary,packing,across⟩⟩

open VTHam.Records

variable {K : Type} [Fintype K] {m : ℕ}
include L
theorem conditions (req : K → J)
    (twice : Multiplicity (fun b => (↑(U (req b)) : Set V)) 2)
    (room : 2*(m:ℝ) < (M:ℝ)*(q t)^4*u) :
    Pool.Conditions z.choice (fun b => U (req b)) σ (fun b => p (req b)) t m M := by
  have lo := z.start.monotone z.T_le
  have qp := z.start.positive
  exact ⟨z.start.tp,z.start.ready,by linarith only [z.start.small],
    by linarith only [lo],by linarith only [lo],twice,
    fun b => L.calibrated _,fun b => L.low _,
    fun b => L.fits.ordinary_cap z.start (L.low _),
    fun b v _ => L.thin _ _,fun b => L.sparse _,
    fun b => room.trans_le (mul_le_mul_of_nonneg_left (L.low (req b)) (by positivity))⟩

end Layout
end VTHam.Layers
end
end

section
/-!
# A6. Matching external copies using the shared cross support

Only the width sum and a signed paper charge remain to check at a call
site. No signed estimate is required for the frozen copies.
-/
noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Layers
open Parameters Sampling Triples

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A F : Finset V}
  {d M t q₀ D N C : ℕ} {ε μ u : ℝ}


variable {J : Type} [Fintype J] {z : World G d M t q₀ D N C ε μ u}
  {σ : V → ℝ} {U : J → Finset V} {p : J → ℝ}
open Extension

variable {L : Layout z σ F U p} {i j l : J} {T H : SimpleGraph V} {S : Finset V}
  {α κ w : ℝ} {x y : V → ℝ} {a r : ℝ}

def Related (U : J → Finset V) (p : J → ℝ) (i j : J) :=
  Disjoint (U i) (U j) ∨ p i ≤ p j

lemma Related.self (U : J → Finset V) (p : J → ℝ) (i : J) : Related U p i i :=
  Or.inr le_rfl

def Bill (L : Layout z σ F U p) (i : J) (T : SimpleGraph V) (w : ℝ) :=
  ∀ {x y a r}, Receipt z σ F U p i x y a r →
    Paper.price T (extend (U i) x y) ≤ Parameters.price t D ε*w*(a/p i)

lemma Receipt.rate (h : Receipt z σ F U p i x y a r) :
    0 ≤ a/p i := div_nonneg h.receiver.nonneg h.receiver.pos.le

lemma Receipt.price (h : Receipt z σ F U p i x y a r)
    (L : Layout z σ F U p) (sample : Support G z.R z.P H S u α κ T)
    (reg : Region H S (U j) (U l) F)
    (rel : Related U p i j) (other : Related U p i l)
    (ap : 0 < α) (ks : 1 ≤ κ) :
    Paper.price T (extend (U i) x y) ≤
      κ * (412*(p j*p l/α) + 16000*quarter κ*(p j+p l))*(a/p i) := by
  have low := L.low j
  have up := z.base.up
  refine Sampling.bill sample reg z.sm h.receiver (L.compatible i j rel)
    (L.compatible i l other) (h.outer _) (h.outer _) (h.pair _ _)
    (by linarith only [low,L.pos l]) up.le ap ks (L.high j) ?_
  have fee : u^2/100 ≤ p j * p l := by
    have t := mul_le_mul low (L.low l) up.le (L.pos j).le
    linarith only [t,sq_nonneg u]
  exact (Sampling.ice z.P _ _ r).trans (h.ice.trans (mul_le_mul_of_nonneg_right fee h.rate))

lemma Receipt.bounded (L : Layout z σ F U p)
    (sample : Support G z.R z.P H S u α κ T) (reg : Region H S (U j) (U l) F)
    (rel : Related U p i j) (other : Related U p i l)
    (ap : 0 < α) (ks : 1 ≤ κ) (kp : κ ≤ D)
    (left : p j ≤ w) (right : p l ≤ w) (cost : ε*(p j*p l) ≤ α*w) : Bill L i T w := by
  intro x y a r h
  refine (h.price L sample reg rel other ap ks).trans (mul_le_mul_of_nonneg_right ?_ h.rate)
  have ep := z.start.ep
  have wp := (L.pos j).trans_le left
  have low : p j * p l / α ≤ w/ε := by
    rw [div_le_div_iff₀ ap ep]
    linarith only [cost]
  have sum : p j + p l ≤ 2*(w/ε) := by
    have m : w ≤ w/ε := (le_div_iff₀ ep).mpr
      (mul_le_of_le_one_right wp.le (by linarith only [z.start.cap]))
    linarith only [m,left,right]
  have paid : quarter κ*(p j + p l) ≤ 2*(w/ε) :=
    (mul_le_of_le_one_left (add_nonneg (L.pos j).le (L.pos l).le) (quarter_small ks)).trans sum
  have kn : 0 ≤ κ := by linarith only [ks]
  calc
    _ ≤ κ * (100000*(w/ε)) := mul_le_mul_of_nonneg_left
      (by linarith only [low,paid,div_pos wp ep]) kn
    _ ≤ ((t:ℝ)+D) * (100000*(w/ε)) := mul_le_mul_of_nonneg_right
      (kp.trans (le_add_of_nonneg_left (by positivity))) (by positivity)
    _ = _ := by unfold Parameters.price; ring

lemma same_region (H : SimpleGraph V) (U F : Finset V) :
    Region H U U U F :=
  ⟨fun _ h => mem_union_left _ (mem_union_left _ h),fun _ _ a b _ => Or.inl ⟨a,b⟩⟩

lemma Ordinary.bill (h : Ordinary L j T) (rel : Related U p i j) :
    Bill L i T (p j) :=
  Receipt.bounded L h.support (same_region _ _ _) rel rel (L.pos j)
    z.start.one z.D_le le_rfl le_rfl
    (mul_le_of_le_one_left (by have := L.pos j; positivity) (by linarith only [z.start.cap]))

lemma Packing.bill (h : Packing L j T) (rel : Related U p i j) :
    Bill L i T (p j) := by
  have pp := L.pos j
  intro x y e r h'
  refine Receipt.bounded L h.sample (same_region _ _ _) rel rel
    (mul_pos (z.start.ep.trans_le z.walk.low) pp) (z.start.one.trans z.D_le) le_rfl
    le_rfl le_rfl ?_ h'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right z.walk.low (mul_nonneg pp.le pp.le)

lemma Across.bill (h : Across L j l T)
    (rel : Related U p i j) (other : Related U p i l) :
    Bill L i T (p l) := by
  intro x y e r h'
  refine Receipt.bounded L h.sample (Cross.region h.dis) rel other (L.pos l)
    z.start.one z.D_le h.le le_rfl ?_ h'
  exact (mul_le_of_le_one_left (mul_nonneg (L.pos j).le (L.pos l).le)
    (by linarith only [z.start.cap])).trans (mul_le_mul_of_nonneg_right h.le (L.pos l).le)

lemma Across.permit (h : Across L j i T) (b : Receipt z σ F U p i x y a r) :
    4/(t:ℝ)*Paper.price T (extend (U i) x y) ≤
      (1648*p j + p i/1000)*(a/p i) := by
  have rel : Related U p i j :=
    Or.inl (h.dis.symm.mono_right (subset_union_left))
  have raw := b.price L h.sample (Cross.region h.dis) rel (Related.self U p i)
    (L.pos i) z.start.one
  rw [mul_div_cancel_right₀ _ (L.pos i).ne'] at raw
  have tp := z.tpos
  have fee : quarter (t:ℝ)*(p j+p i) ≤ (1/1000000000)*(p i+p i) :=
    mul_le_mul z.start.small (add_le_add h.le le_rfl)
      (add_nonneg (L.pos j).le (L.pos i).le) (by norm_num)
  refine (mul_le_mul_of_nonneg_left raw (show 0 ≤ 4/(t:ℝ) by positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ tp.ne']
  exact mul_le_mul_of_nonneg_right (by linarith only [fee,L.pos i]) b.rate

lemma copy_allowance {A : ℝ} (L : Layout z σ F U p)
    (room : p j + A ≤ beta t D ε*p i) :
    Parameters.price t D ε*A + 2*(u^2/100) + 4*(1648*p j+p i/1000) ≤ p i/2 := by
  have bp := z.start.bill
  have ep := z.start.ep
  have size : 4*1648 ≤ Parameters.price t D ε := by
    rw [Parameters.price,le_div_iff₀ ep]
    linarith only [z.start.one,z.start.cap,Nat.cast_nonneg (α := ℝ) D]
  have val : Parameters.price t D ε*(p j + A) ≤ p i/100 := by
    refine (mul_le_mul_of_nonneg_left room bp.le).trans_eq ?_
    unfold beta
    field_simp
  have sq : u^2 ≤ p i := by
    rw [pow_two]
    exact (mul_le_of_le_one_left z.base.up.le z.base.us).trans (L.low i)
  linarith only [val,mul_le_mul_of_nonneg_right size (L.pos j).le,sq,L.pos i]

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K]
  {src : I → V} {b : E → V} {family : K → SimpleGraph V} {times : K → ℕ} {width : K → ℝ}

/-- Simultaneous supplement for an arbitrary set of free and frozen
copies. The final matching need not use the pairing in the paper charge. -/
theorem supplement (inside : Ordinary L i T) (across : Across L j i H)
    (paid : ∀ k, Bill L i (family k) (width k))
    (room : p j + (∑ k, (times k:ℝ)*width k) ≤ beta t D ε * p i)
    (charge : Copies.Charged src σ family times)
    (two : Copies.Twice (Sum.elim src b)) (outer : ∀ v, src v ∈ U j)
    (frozen : ∀ v, b v ∈ F) (bal : ∑ v, σ (b v) = 0) :
    ∃ m : (Hall.adjoin (T.induce (U i : Set V))
      (Copies.link H (U i) (Sum.elim src b))).Subgraph, m.IsPerfectMatching := by
  obtain ⟨v,s,rfl⟩ := inside
  have tp := z.tpos
  refine Copies.matching (A := H) (c := 4/(t:ℝ)) s charge two frozen bal ?_ (by positivity) ?_ ?_
  · intro x y e
    exact (L.calibrated i).sides.opposite x y (z.sm.positive x y (across.sample.ambient e))
  · intro k
    refine across.bounds.licenses ?_
    cases k with
    | inl w => exact mem_union_left _ (outer w)
    | inr w => exact mem_union_right _ (frozen w)
  intro X bin
  obtain ⟨Y,e,r,h⟩ := L.inspect i X bin
  refine ⟨Y,e,r,h.receiver,h.tested,h.outer i,?_⟩
  exact Copies.budget (fun k => paid k h) ((ice_cost _ _ _ _).trans h.ice)
    (across.permit h) (L.pos i) h.receiver.nonneg (copy_allowance L room)

end VTHam.Layers
end
end

section
/-!
The placement determines all of the ordinary, packing and cross
supports at once. The same sampled graphs are used in the estimates
and in the subsequent graph constructions.
-/

namespace VTHam.Widths
noncomputable section

open SimpleGraph Exits
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
  {z : Layers.World G d M t q₀ D N C ε μ u} {σ : V → ℝ}
  {p : Placement ℓ V}

abbrev LaidOut (z : Layers.World G d M t q₀ D N C ε μ u) (σ : V → ℝ)
    (F : Finset V) (p : Placement ℓ V) (b : ℕ) :=
  Layers.Layout z σ F (fun r => (p.layer r).toFinset) (fun r => r.mass b)

structure Samples (L : LaidOut z σ F p b) where
  J : Request ℓ → SimpleGraph V
  Γ : Request ℓ → SimpleGraph V
  K : Cross ℓ → SimpleGraph V
  ordinary : ∀ r, Layers.Ordinary L r (J r)
  packing : ∀ r, Layers.Packing L r (Γ r)
  across : ∀ r, Layers.Across L r.val.1 r.val.2 (K r)

namespace Samples
variable {L : LaidOut z σ F p b}

theorem exists_samples (L : LaidOut z σ F p b) (hℓ : 0 < ℓ) (hb : 0 < b) :
    Nonempty (Samples L) := by
  have aux (r : Cross ℓ) : ∃ T, Layers.Across L r.val.1 r.val.2 T := by
    apply L.across _ _ _ (cross_width r hℓ hb)
    exact Finset.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (p.apart r.property.1)
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
  choose J hJ using L.ordinary
  choose Γ hΓ using L.packing
  choose K hK using aux
  exact ⟨J,Γ,K,hJ,hΓ,hK⟩

variable (S : Samples L)

lemma J_le (r : Request ℓ) : S.J r ≤ G := (S.ordinary r).support.ambient

lemma Γ_le (r : Request ℓ) : S.Γ r ≤ G := (S.packing r).sample.ambient

lemma K_le (r : Cross ℓ) : S.K r ≤ G := (S.across r).sample.ambient

lemma pack (r : Request ℓ) : PackingSupport G (S.Γ r) (p.layer r) D M q₀ :=
  packing_support z.freq z.start.ep (S.packing r).sample.allowed (S.packing r).degrees
    z.start.density

lemma cuts (r : Request ℓ) : TreeCuts G (S.J r) (p.layer r) t :=
  ⟨S.J_le r,(S.ordinary r).support.inside,
    fun v => by exact_mod_cast (S.ordinary r).degree v,
    fun _ sub left right => (S.ordinary r).tree_cut sub left right⟩

lemma references (flip : ∀ ⦃x y⦄, G.Adj x y → p.side x ≠ p.side y) :
    Nonempty (References p S.J) := by
  refine References.of_valency ?_ (fun r _ _ e => flip (S.J_le r e))
  intro r
  have mat : ∃ H, H ≤ S.J r ∧
      Join.Cancel.valency H = Join.Cancel.mass (↑(p.layer r).toFinset : Set V) :=
    Join.Cancel.reference (fun _ _ e => e) (S.ordinary r).perfect
  rw [Set.coe_toFinset] at mat
  exact mat

lemma starts (r : Cross ℓ) (ratio : r.val.2.mass b = 60*r.val.1.mass b)
    {X : Set V} (le : X ⊆ p.layer r.val.1) :
    Starts G (S.Γ r.val.2) (S.K r) X (p.layer r.val.2) := by
  refine starts_of_cross ?_ (S.across r).bounds ratio (S.K_le r)
    ((p.apart r.property.1).mono_left le) (S.Γ_le _)
  intro v hv
  exact Finset.mem_union_left _ (Set.mem_toFinset.mpr (le hv))

end Samples

end
end VTHam.Widths
end

section
/-!
The budget in the statement counts original vertices. In the cover
there are two excluded copies of each, and cancelling groups may
cost up to twice another full block for every excluded point.
-/
noncomputable section
namespace VTHam.Scale

lemma allowance {μ : ℝ} (hp : 0 < μ) (N : ℕ) :
    ∃ c : ℕ, 0 < c ∧ (8:ℝ)*N ≤ μ^2*c := by
  obtain ⟨c,h⟩ := exists_nat_gt (8*(N:ℝ)/μ^2)
  refine ⟨c+1,by omega,?_⟩
  rw [mul_comm (μ^2)]
  exact (div_le_iff₀ (by positivity : 0 < μ^2)).mp
    (h.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))

lemma small_exclusion {μ : ℝ} {N d n c f : ℕ}
    (budget : (8:ℝ)*N ≤ μ^2*c) (hd : c ≤ d) (hn : c*n ≤ d) (hf : f ≤ 2*n) :
    ((2*(f+2)*N : ℕ):ℝ) ≤ μ^2*d := by
  have base : (f:ℝ) ≤ 2*n := by exact_mod_cast hf
  have one : (c:ℝ) ≤ d := by exact_mod_cast hd
  have use : (c:ℝ)*n ≤ d := by exact_mod_cast hn
  have upper : (2:ℝ)*(f+2)*N ≤ 4*(N:ℝ)*(n+1) := by
    linarith only [mul_le_mul_of_nonneg_right base (Nat.cast_nonneg (α := ℝ) N)]
  have h := mul_le_mul_of_nonneg_right budget (show 0 ≤ (n:ℝ)+1 by positivity)
  have le := mul_le_mul_of_nonneg_left (add_le_add use one) (sq_nonneg μ)
  push_cast
  linarith only [h,upper,le]

lemma large_minimum {ε : ℝ} (ep : 0 < ε) (M₀ : ℕ) :
    ∃ d₀ : ℕ, ∀ d M : ℕ, d₀ ≤ d → 2*ε*d+1 ≤ (M:ℝ) → M₀ ≤ M := by
  obtain ⟨d₀,h⟩ := exists_nat_gt ((M₀:ℝ)/(2*ε))
  refine ⟨d₀,fun d M hd hm ↦ ?_⟩
  have le : (M₀:ℝ) ≤ d*(2*ε) :=
    (div_le_iff₀ (by positivity : 0 < 2*ε)).mp (h.le.trans (Nat.cast_le.mpr hd))
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [le,hm])

end VTHam.Scale
end
end

section
/-!
Selection of a single lift. Choices on the free groups are fixed by
the permutation. The frozen choices may then be made independently.
-/
noncomputable section
open SimpleGraph Finset
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Source
open Layers Layers.Triples Layers.Tiling Widths Target

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {X S A F : Finset V} {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}

variable {z : Setting G.bipartiteDoubleCover d M t q₀ D ℓ 2 ε μ}

def selected (R : Finset V) (g : Placement ℓ (V ⊕ V)) (a : V → Bool) (x : V) : Bool :=
  if x ∈ R then decide (g.live (.inl x)) else a x

lemma select_free (g : Placement ℓ (V ⊕ V)) {R : Finset V} (a : V → Bool)
    (choose : ∀ x ∈ R, g.live (.inl x) ↔ ¬g.live (.inr x)) (x : V) (hx : x ∈ R) :
    g.live (pickSide (selected R g a) x) := by
  change g.live (if selected R g a x then .inl x else .inr x)
  by_cases b : g.live (.inl x)
  · simpa [selected,hx,b] using b
  · have c : g.live (.inr x) := not_not.mp (mt (choose x hx).mpr b)
    simpa [selected,hx,b] using c

lemma free_selected (g : Placement ℓ (V ⊕ V)) {R : Finset V} (a : V → Bool)
    (choose : ∀ x ∈ R, g.live (.inl x) ↔ ¬g.live (.inr x))
    (active : ∀ y, g.live y → projectSide y ∈ R) (y : V ⊕ V) (hy : g.live y) :
    pickSide (selected R g a) (projectSide y) = y := by
  have hr := active y hy
  cases y with
  | inl x =>
    change x ∈ R at hr
    simp [projectSide,pickSide,selected,hr,hy]
  | inr x =>
    change x ∈ R at hr
    have h : ¬ g.live (.inl x) := fun e ↦ (choose x hr).mp e hy
    simp [projectSide,pickSide,selected,hr,h]

theorem chooseLift (T : Scene z ℓ 2) (dis : Disjoint X S)
    (hm : Target.Matching S H) (hn : ¬G.IsBipartite) (mark : Target.Marked G X H)
    {R : Finset V} (blocked : ∀ x ∈ X ∪ S, x ∉ R) (even : Even R.card)
    (sign : T.g.side = Sum.isLeft) (excluded : ∀ y, y ∈ T.F ↔ projectSide y ∉ R)
    (choose : ∀ x ∈ R, T.g.live (.inl x) ↔ ¬T.g.live (.inr x)) :
    ∃ c, Nonempty (Retain T (liftDeleted (pickSide c) X)
      (S.map (pickSide c)) (H.map (pickSide c))) := by
  let W := Xᶜ \ R
  have sub : S ⊆ W := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_compl.mpr (disjoint_right.mp dis hv),blocked _ (mem_union_right _ hv)⟩
  have free : Xᶜ \ W = R := by
    ext v
    have h : v ∈ X → v ∉ R := fun m ↦ blocked _ (mem_union_left _ m)
    simp only [W,mem_sdiff,mem_compl]
    tauto
  obtain ⟨a,ha⟩ := hm.choose_frozen sub (show W ⊆ Xᶜ from sdiff_subset)
    (free.symm ▸ even) hn mark
  let c := selected R T.g a
  have agree (x) (hx : x ∈ W) : c x = a x := by simp [c,selected,(mem_sdiff.mp hx).2]
  have active (y) (hy : T.g.live y) : projectSide y ∈ R :=
    not_not.mp fun bad ↦ T.active y hy ((excluded _).mpr bad)
  refine ⟨c,⟨W.map (pickSide c),hm.lift _,map_subset_map.mpr sub,?_,?_,?_⟩⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rw [excluded,project_pick c x]
    exact (mem_sdiff.mp hx).2
  · rw [sign]
    exact (ha c agree).2
  · intro y
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := survivor_in_range _ hy
      by_cases f : x ∈ R
      · exact .inr (select_free T.g a choose x f)
      · exact .inl (mem_map.mpr ⟨x,mem_sdiff.mpr
          ⟨mem_compl.mpr (mt (mem_liftDeleted _ _ _).mpr hy),f⟩,rfl⟩)
    · rintro (hy|hy)
      · obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact mt (mem_liftDeleted _ _ _).mp (mem_compl.mp (mem_sdiff.mp hx).1)
      · have f := active y hy
        have h : projectSide y ∉ X := fun m ↦ blocked _ (mem_union_left _ m) f
        have e : pickSide c (projectSide y) = y := free_selected T.g a choose active y hy
        exact e ▸ (show pickSide c (projectSide y) ∉ liftDeleted (pickSide c) X from
          mt (mem_liftDeleted _ _ _).mp h)

end VTHam.Source
end
end

section
/-!
Use the complete finite list of requests. Its size is fixed before
the degree threshold is chosen. No later choice of switches, gates
or cut edges can change the placement of a point.
-/
noncomputable section
open SimpleGraph Finset
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
open VT73.Ten.Shortcuts

namespace VTHam.Source
open Layers Layers.Triples Layers.Tiling Widths Target

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
    {X S A F : Finset V} {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}

variable {z : Setting G d M t q₀ D ℓ b ε μ}
    {U W : Finset (Finset V)} {e : G ≃g G}

abbrev BoardFor (z : Setting G d M t q₀ D ℓ b ε μ)
    (A F : Finset V) (U W : Finset (Finset V)) (e : G ≃g G) :=
  Board G z.P A F (groupSize ℓ b) (Parameters.L (groupSize ℓ b) t ^ 10) U W e

abbrev Labels (z : Setting G d M t q₀ D ℓ b ε μ)
    (A : Finset V) (U W : Finset (Finset V)) (e : G ≃g G) :=
  ShuffleBlocks z.P ℓ b 1025 (key A e U W) (root (U ∪ W)) (polarity A) (dead U W)

lemma test_left (J : Type) [Fintype J] : Fintype.card J ≤ testCount J :=
  Nat.le_add_right _ _

lemma test_right (J : Type) [Fintype J] : Fintype.card (J × Query J) ≤ testCount J :=
  Nat.le_add_left _ _

set_option maxHeartbeats 800000 in
theorem distribute (B : BoardFor z A F U W e) (L : Labels z A U W e)
    (hs : L.side = face A)
    (size : ((2*(F.card+2)*groupSize ℓ b : ℕ):ℝ) ≤ μ^2*d) :
    ∃ (x : V → Equiv.Perm (Label ℓ b 1025)) (T : Scene z ℓ b),
      T.g = L.placement x ∧ T.F = dead U W ∧ T.A = A := by
  have low (j : Request ℓ) : unitWidth ℓ b ≤ L.deck.width j :=
    least j L.length L.copies
  obtain ⟨x,h⟩ := z.draw (J := Request ℓ) (Z := Label ℓ b 1025) B L.deck size low
    (test_left (Request ℓ)) (test_right (Request ℓ))
  let S : Scene z ℓ b :=
    ⟨A,B.shore_left,L.placement x,hs,dead U W,fun _ hx ↦ hx.1,(fun j => L.deck.set j x),L.chosen x,h⟩
  exact ⟨x,S,rfl,rfl,rfl⟩

lemma faces {c : V → Bool} (x : V) :
    face (colorSide c true) x = c x := by
  simp [face,colorSide]

lemma shores {c : V → Bool} (bip : ProperSides G c) :
    shore G (colorSide c true) := by
  intro x y e
  have h := bip e
  simp only [colorSide,mem_filter,mem_univ,true_and]
  cases hx : c x <;> cases hy : c y <;> simp_all

lemma upper {L : ℝ} {P : Weight V} (board : Board G P A F N L U W e) :
    ((live (U ∪ W)).filter fun x ↦ face A x = true) = live U := by
  have eq : live (U ∪ W) = live U ∪ live W := Tiling.both
  ext x
  simp only [eq,mem_filter,mem_union,face,decide_eq_true_eq]
  exact ⟨fun h ↦ h.1.resolve_right fun m ↦ mem_compl.mp (board.right m) h.2,
    fun h ↦ ⟨.inl h,board.left h⟩⟩

lemma lower {L : ℝ} {P : Weight V} (board : Board G P A F N L U W e) :
    ((live (U ∪ W)).filter fun x ↦ face A x = false) = live W := by
  have eq : live (U ∪ W) = live U ∪ live W := Tiling.both
  ext x
  simp only [eq,mem_filter,mem_union,face,decide_eq_false_iff_not]
  exact ⟨fun h ↦ h.1.resolve_left fun m ↦ h.2 (board.left m),
    fun h ↦ ⟨.inr h,mem_compl.mp (board.right h)⟩⟩

end VTHam.Source
end
end

section
/-!
# All fixed connections in each of the two families

The first construction stays within the specified auxiliary graph.
The second construction includes the extensions chosen before A was
assembled. It also retains the prescribed matching as an induced graph.
-/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks Exits
open Cancel
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {ℓ n : ℕ} {p : Widths.Placement ℓ V}
    {G J P : SimpleGraph V} {σ : V → ℝ} {I S : Set V}
    {Q B : PackRows V (Fin (ℓ^2)) n} {o : OrdinaryRows G B}
    {A : PackRows V (Fin ℓ) n} {u : OrdinaryRows G A}
    {h : 0 < ℓ} {M : Fin (ℓ^2) → D → SimpleGraph V}

/-- These data are available before the A insertion matchings are
chosen. No resolution of the tips is part of the input. -/
structure FirstData (p : Widths.Placement ℓ V) (h : 0 < ℓ) (σ : V → ℝ)
    (M : Fin (ℓ^2) → D → SimpleGraph V) (u : OrdinaryRows G A)
    (Q : PackRows V (Fin (ℓ^2)) n) (J : SimpleGraph V) where
  recv : ∀ i, Receivers p false h i G σ (M i)
  costs : ∀ (i : Fin (ℓ^2)) (hi : i.val < ℓ), OrdinaryBill (u.row ⟨i.val,hi⟩) (M i)
  packed : ∀ i, Q.Γ i ≤ ⨆ j, M i j
  supports : ∀ i, (recv i).first.supports ⊔ (recv i).second.supports ≤ J
  final : FinalData p false h G J σ
  reach : Rows.lastChords u ≤ J
  zero : ∃ H, H ≤ G ⊓ J ∧ valency H = mass (first p false)

/-- B's insertion matchings can be fixed before choosing the return
paths. They make no use of a switch state or of the prescribed graph. -/
structure SecondData (p : Widths.Placement ℓ V) (h : 0 < ℓ) (σ : V → ℝ)
    (M : Fin (ℓ^2) → D → SimpleGraph V) (F : GateRows o Q) where
  recv : ∀ i, Receivers p true h i G σ (M i)
  costs : ∀ i, OrdinaryBill (o.row i) (M i)
  gates : ∀ i, GateBill (F.row i) (M i)
  final : FinalData p true h G ⊤ σ

theorem firstFixed (large : 2 ≤ ℓ) (a : Placed p false u) (q : Gates p Q)
    (F : GateRows o Q) (data : FirstData p h σ M u Q J) :
    Ready (rank p false) (2*count ℓ) F.aPairs ⊥ G J
      (footprint p false A F.aPoints ∅) (boundary p false)
      (A.covered ∪ F.aPoints) := by
  have start := Ready.referenceReturn (R := F.aPairs) data.zero (high p false large)
  have start' : Ready (rank p false) (2*count ℓ) F.aPairs ⊥ G J
      (first p false ∪ ∅) (first p false) ∅ := by rwa [Set.union_empty]
  have off : Disjoint F.aPairs.support A.area := by
    rw [F.a_matching.support]
    exact (q.separate a).symm.mono_left (F.a_sub.trans Q.included)
  have stop := a.finalStage data.final data.reach off
  have got := a.complete (W := fun i => (F.row i).aPoints)
    (X := fun i => (F.row i).aPoints) (K := fun _ => ⊥) large
    (q.part F) (Set.empty_subset _) start'
    (fun i => firstAt a q F (data.recv i) (data.costs i) (data.packed i) (data.supports i))
    stop
  simp only [iSup_bot,sup_bot_eq] at got
  exact got

theorem secondFixed (large : 2 ≤ ℓ) (a : Placed p true o) (q : Gates p Q)
    (F : GateRows o Q) (data : SecondData p h σ M F)
    (away : S ⊆ margin p) (out : I ⊆ margin p)
    (start : Ready (rank p true) (2*count ℓ) ⊥ P (guarded G P S) ⊤
      (first p true ∪ I) (first p true) ∅) :
    Ready (rank p true) (2*count ℓ) ⊥ (P ⊔ F.extensions) (guarded G P S) ⊤
      (footprint p true B (Q.area \ F.aPoints) I) (boundary p true) B.covered := by
  have clean : Disjoint (boundary p true) (margin p) :=
    avoid p true h (fun _ e => margin_out e)
  have stop := a.finalStage data.final le_top
    (by simp : Disjoint (⊥ : SimpleGraph V).support B.area)
  have endOff : Disjoint (final p true ∪ Rows.lastUsed o) S :=
    (Set.disjoint_union_left.mpr
      ⟨clean.mono_left (boundary_right p true _),a.last_margin.symm⟩).mono_right away
  have got := a.complete (W := fun i => Q.layer i \ (F.row i).aPoints)
    (X := fun _ => ∅) (K := fun i => (F.row i).path.graph)
    large (q.assigned F) out start
    (fun i => (secondAt a q F (data.recv i) (data.costs i) (data.gates i)).guard (by
      have ext : Disjoint (p.zone (Widths.exterior true i)) (margin p) :=
        (margin_ext p true i).symm
      have ins := Set.union_subset (a.spare_inside i)
        ((q.assigned F i).trans (gateZone p true i))
      exact (Set.disjoint_union_left.mpr
        ⟨clean.mono_left (inner_part p true i),ext.mono_left ins⟩).mono_right away))
    (stop.guard endOff)
  rw [Gates.split] at got
  simp only [Set.iUnion_empty,Set.union_empty] at got
  exact got

end VTHam.Join.Coordinates
end
end

