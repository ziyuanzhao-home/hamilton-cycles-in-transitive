import VTHam.Development.Assembly
import VTHam.Development.Partitions
import VTHam.Exits.GateRows
import VTHam.Exits.Tables
import VTHam.Front.Census
import VTHam.Front.Join
import VTHam.Front.Opened
import VTHam.Widths.Insertion
import VTHam.Widths.Parameters

section
/-!
# The two territories and the reserve cover all retained vertices

The proof uses the physical blocks only. The set W of frozen vertices
in the second table can be a proper subset of the frozen set.
-/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks Exits Widths
open scoped Classical

variable {V : Type} {ℓ n : ℕ} {p : Widths.Placement ℓ V} {s t : Bool}
    {G : SimpleGraph V} {P : PackRows V (Fin (rows ℓ s)) n}
    {O : OrdinaryRows G P} {Q B : PackRows V (Fin (ℓ^2)) n}
    {o : OrdinaryRows G B} {A : PackRows V (Fin ℓ) n} {u : OrdinaryRows G A}

def base (p : Widths.Placement ℓ V) (s : Bool)
    (P : PackRows V (Fin (rows ℓ s)) n) : Set V := columns p s ∪ P.area

lemma reserves (p : Widths.Placement ℓ V) :
    p.zone (reserve ℓ) = switchPair p ∪ allCores p := by rw [reserve_zone,switch_zones]

lemma straight_clear (p : Widths.Placement ℓ V) (s : Bool) (h : 0 < ℓ) :
    Disjoint (area p s) (margin p) := by
  refine Disjoint.mono_left (Set.subset_union_left (t := lastZone p s)) ?_
  rw [straight_full p s h]
  exact Set.disjoint_iUnion_left.mpr fun _ => (margin_col p s _).symm

namespace Placed
variable (a : Placed p s O)
include a

lemma live_area : base p s P ⊆ {x | p.live x} := by
  rintro x (h|h)
  · obtain ⟨_,hx⟩ := Set.mem_iUnion.mp h
    exact hx.1
  · obtain ⟨i,hx⟩ := Set.mem_iUnion.mp h
    rw [a.whereRows i] at hx
    exact hx.1

lemma aside : Disjoint (base p s P) (margin p) :=
  Set.disjoint_union_left.mpr
    ⟨Set.disjoint_iUnion_left.mpr fun _ => (margin_col p s _).symm,a.avoids.symm⟩

lemma nocol (t : Bool) : Disjoint (columns p t) P.area := by
  refine Set.disjoint_iUnion_left.mpr fun _ => Set.disjoint_iUnion_right.mpr fun i => ?_
  rw [a.whereRows i]
  exact p.separate (Block.disjoint fun h => by cases h)

lemma nogate (q : Gates p Q) : Disjoint (base p s P) Q.area := by
  refine Set.disjoint_union_left.mpr ⟨?_,q.separate a⟩
  refine Set.disjoint_iUnion_left.mpr fun _ => Set.disjoint_iUnion_right.mpr fun i => ?_
  rw [q i]
  exact p.separate (Block.disjoint fun h => by cases h)

end Placed

namespace Gates

lemma live_area (q : Gates p Q) : Q.area ⊆ {x | p.live x} := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  rw [q i] at hi
  exact hi.1

lemma aside (q : Gates p Q) : Disjoint Q.area (margin p) := by
  refine Set.disjoint_iUnion_left.mpr fun i => ?_
  rw [q i]
  exact ((margin_ext p false i).mono_right (gateZone p false i)).symm

end Gates

lemma distinct (a : Placed p false u) (b : Placed p true o) :
    Disjoint (base p false A) (base p true B) := by
  refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,b.nocol false⟩,
    Set.disjoint_union_right.mpr ⟨(a.nocol true).symm,?_⟩⟩
  · refine Set.disjoint_iUnion_left.mpr fun _ => Set.disjoint_iUnion_right.mpr fun _ => ?_
    exact p.separate (Block.disjoint fun h => by cases h)
  · refine Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_right.mpr fun j => ?_
    erw [a.whereRows i,b.whereRows j]
    exact p.separate (Block.disjoint fun h => by cases h)

lemma active_cover (a : Placed p false u) (b : Placed p true o) (q : Gates p Q) :
    base p false A ∪ base p true B ∪ Q.area ∪ p.zone (reserve ℓ) = {x | p.live x} := by
  refine Set.Subset.antisymm (Set.union_subset
    (Set.union_subset (Set.union_subset a.live_area b.live_area) q.live_area)
    (fun _ hx => hx.1)) ?_
  intro x hx
  obtain ⟨i,hi,_⟩ := p.partition x hx
  cases i with
  | column s j =>
    cases s
    · exact .inl (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨j,hi⟩))))
    · exact .inl (.inl (.inr (.inl (Set.mem_iUnion.mpr ⟨j,hi⟩))))
  | ordinary i =>
    cases i with
    | inl j =>
      refine .inl (.inl (.inl (.inr (Set.mem_iUnion.mpr ⟨j,?_⟩))))
      erw [a.whereRows j]
      exact hi
    | inr j =>
      refine .inl (.inl (.inr (.inr (Set.mem_iUnion.mpr ⟨j,?_⟩))))
      erw [b.whereRows j]
      exact hi
  | gate i =>
    exact .inl (.inr (Set.mem_iUnion.mpr ⟨i,by rw [q i]; exact hi⟩))
  | switches i =>
    exact .inr ⟨hx,mem_reserve.mpr (.inl ⟨i,Block.mem_cells.mp hi.2⟩)⟩
  | tree i j =>
    exact .inr ⟨hx,mem_reserve.mpr (.inr ⟨i,j,Block.mem_cells.mp hi.2⟩)⟩

variable {S X W : Finset V} {Z I : Set V} {k : ℕ}

lemma inactive_margin (inactive : ∀ x, p.live x → x ∉ W) :
    (↑W : Set V) ⊆ margin p :=
  fun x hx => Or.inl (fun h => inactive x h hx)

lemma offFirst (a : Placed p false u) (q : Gates p Q) (part : Z ⊆ Q.area) :
    Disjoint (territory p false A Z ∅) (margin p) := by
  unfold territory
  rw [Set.union_empty]
  exact Set.disjoint_union_left.mpr ⟨a.aside,q.aside.mono_left part⟩

lemma released (p : Widths.Placement ℓ V) :
    switchPair p ∪ allCores p ⊆ margin p := by
  rw [← reserves]
  exact fun _ h => Or.inr h

lemma noCores (a : Placed p false u) (q : Gates p Q) (F : GateRows o Q) :
    Disjoint (territory p false A F.aPoints ∅) (allCores p) :=
  (offFirst a q (F.a_sub.trans Q.included)).mono_right
    (Set.subset_union_right.trans (released p))

lemma release_eq :
    territory p true B Z (I ∪ ↑W) = territory p true B Z ↑W ∪ I := by
  unfold territory
  ac_rfl

theorem census (a : Placed p false u) (b : Placed p true o) (q : Gates p Q)
    (part : Z ⊆ Q.area) (inactive : ∀ x, p.live x → x ∉ W) (frozen : S ⊆ W)
    (retain : ∀ x, x ∉ X ↔ x ∈ W ∨ p.live x) {c : Circuit V k}
    (eq : c.graph.support = territory p false A Z ∅) :
    Front.Census c (territory p true B (Q.area \ Z) ↑W) (switchPair p ∪ allCores p) X S := by
  have fw := inactive_margin inactive
  have off := offFirst a q part
  have other : Disjoint (base p false A ∪ Z) (base p true B ∪ (Q.area \ Z)) :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨distinct a b,(a.nogate q).mono_right Set.sdiff_subset⟩,
       Set.disjoint_union_right.mpr ⟨(b.nogate q).symm.mono_left part,Set.disjoint_sdiff_right⟩⟩
  constructor
  · rw [eq]
    refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,off.mono_right fw⟩,
      off.mono_right (released p)⟩
    unfold territory
    rw [Set.union_empty]
    exact other
  · have no : Disjoint (↑W : Set V) (p.zone (reserve ℓ)) :=
      Set.disjoint_left.mpr fun x hx hy => inactive x hy.1 hx
    rw [← reserves]
    refine Set.disjoint_union_left.mpr ⟨?_,no⟩
    exact (Set.disjoint_union_left.mpr
      ⟨b.aside,q.aside.mono_left (Set.sdiff_subset (s := Q.area) (t := Z))⟩).mono_right
      (fun _ h => Or.inr h)
  · rw [eq,← reserves]
    unfold territory
    rw [Set.union_empty]
    change base p false A ∪ Z ∪ (base p true B ∪ (Q.area \ Z) ∪ ↑W) ∪ p.zone (reserve ℓ) = _
    calc
      _ = (↑W : Set V) ∪
          (base p false A ∪ base p true B ∪ (Z ∪ (Q.area \ Z)) ∪ p.zone (reserve ℓ)) := by
        ac_rfl
      _ = _ := by
        rw [Set.union_sdiff_cancel part,active_cover a b q]
        exact Set.ext (fun x => (retain x).symm)
  · exact fun _ hx => .inr (frozen hx)

end VTHam.Join.Coordinates
end
end

section
/-!
Reserve the straight matchings before forming the metric for the
gates. The metric for the second table can be the complete graph,
since none of its turn labels are fixed.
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
variable {z : World G d M t q₀ D N C ε μ u} {T : Scene z ℓ b}
    {k a m l D₁ : ℕ}
open Records Columns

structure Space (z : World G d M t q₀ D N C ε μ u) (m l D₁ : ℕ) : Prop where
  capacity : Pool.Room t D₁ m l
  small : 2*(m : ℝ) < (M : ℝ)*(Parameters.q t)^4*u

namespace Scene
variable (T : Scene z ℓ b)

lemma ready (hℓ : 0 < ℓ) (s : Bool) (r : Space z m l D₁) :
    ∃ Q ≤ G, (∀ x, (Q.neighborSet x).ncard ≤ 4*t^32) ∧
      ∀ J, Q ≤ J → Loom T.g s G J a k l D₁ := by
  let req := step hℓ s
  have eq (j) : (↑(T.U (req j)) : Set V) = T.g.layer (step hℓ s j) := T.sets _
  have tested := T.layout.conditions req (Pool.twice eq) r.small
  exact Pool.offer (z.sides T.sides) tested r.capacity eq T.flip

lemma late (hℓ : 0 < ℓ) (r : Space z m l D₁) :
    Loom T.g true G ⊤ a k l D₁ := by
  obtain ⟨_,_,_,f⟩ := T.ready (a := a) (k := k) hℓ true r
  exact f _ le_top

#print axioms ready

end Scene
end VTHam.Source
end
end

section
/-!
# Receiver certificates with a preview of the supporting graph

For early insertion we delete all cross edges at frozen vertices.
They still exist on the final receiving layer. The deletion can happen
before any cycle choices or splits of external copies.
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

open VTHam.Join.Cancel
variable {L : Layout z σ F U p} {i j : J} {T H K : SimpleGraph V}
  {I : Type} [Fintype I] {Q : I → SimpleGraph V} {w : I → ℝ} {m : I → ℕ}
  {O : Set V}

def trim (F : Finset V) (H : SimpleGraph V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ∉ F ∧ y ∉ F
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

lemma trim_le (F : Finset V) (H : SimpleGraph V) : trim F H ≤ H := fun _ _ h => h.1

lemma price_mono (le : K ≤ H) (f : V → ℝ) : Paper.price K f ≤ Paper.price H f := by
  unfold Paper.price
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun v _ => sum_le_sum fun y _ => ?_
  by_cases h : K.Adj v y
  · rw [if_pos h,if_pos (le h)]
  rw [if_neg h]
  split
  · exact abs_nonneg _
  exact le_rfl

lemma Bill.mono {a : ℝ} (h : Bill L i H a) (sub : K ≤ H) : Bill L i K a := by
  intro x y e r b
  exact (price_mono sub _).trans (h b)

lemma Bill.widen {a b : ℝ} (h : Bill L i H a) (le : a ≤ b) : Bill L i H b := by
  intro x y e r f
  exact (h f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left le z.start.bill.le) f.rate)

lemma Bill.empty {a : ℝ} (L : Layout z σ F U p) (i : J) (n : 0 ≤ a) : Bill L i ⊥ a := by
  intro x y e r f
  have raw := mul_nonneg (mul_nonneg z.start.bill.le n) f.rate
  simpa [Paper.price] using raw

lemma Across.left (h : Across L j i H) {v x : V} (e : (trim F H).Adj v x) :
    (v ∈ U j ∧ x ∈ U i) ∨ (x ∈ U j ∧ v ∈ U i) := by
  rcases h.sample.allowed e.1 with ⟨m,n⟩|⟨m,n⟩
  · exact Or.inl ⟨(mem_union.mp m).resolve_right e.2.1,n⟩
  exact Or.inr ⟨(mem_union.mp m).resolve_right e.2.2,n⟩

lemma Across.kept (h : Across L j i H) {v x : V} (m : v ∈ U j) (e : H.Adj v x) :
    (trim F H).Adj v x := by
  have right := h.bounds.across _ _ (mem_union_left _ m) e
  exact ⟨e,disjoint_left.mp (L.dis j) m,disjoint_left.mp (L.dis i) right⟩

lemma Across.licenses (h : Across L j i H) {v : V} (v₀ : v ∈ U j) :
    1 ≤ ∑ x ∈ U i, if (trim F H).Adj v x then 4/(t:ℝ) else 0 := by
  refine (h.bounds.licenses (mem_union_left _ v₀)).trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  rw [show (trim F H).Adj v x ↔ H.Adj v x from ⟨fun e => e.1,h.kept v₀⟩]

theorem certified (inside : Ordinary L i T) (edge : Across L j i H)
    (sub : K ≤ H) (outside : O ⊆ ↑(U j ∪ F))
    (rows : ∀ v ∈ O, 1 ≤ ∑ x ∈ U i, if K.Adj v x then 4/(t:ℝ) else 0)
    (paid : ∀ l, Bill L i (Q l) (w l))
    (room : p j + (∑ l, (m l:ℝ)*w l) ≤ Parameters.beta t D ε*p i) :
    ∃ r : ReceiverData G σ (U i) F O Q m, r.supports = T ⊔ K := by
  obtain ⟨x,s,rfl⟩ := inside
  have subG : K ≤ G := sub.trans edge.sample.ambient
  have apart : Disjoint (↑(U i) : Set V) O :=
    (Finset.disjoint_coe.mpr edge.dis.symm).mono_right outside
  have opp (v w : V) (e : K.Adj v w) : σ v = -σ w :=
    (L.calibrated i).sides.opposite v w (z.sm.positive _ _ (subG e))
  have nn : 0 ≤ 4/(t:ℝ) := by positivity
  refine ⟨⟨z.R,z.P,d,μ,u,p i,t,K,4/(t:ℝ),z.sm,z.choice,L.calibrated i,x,s,
    subG,opp,nn,apart,rows,?_⟩,rfl⟩
  intro X bin
  obtain ⟨Y,e,r,b⟩ := L.inspect i X bin
  refine ⟨Y,e,r,b.receiver,b.tested,b.outer i,?_⟩
  exact Copies.budget (fun l => paid l b) ((ice_cost _ _ _ _).trans b.ice)
    ((mul_le_mul_of_nonneg_left (price_mono sub _) nn).trans (edge.permit b))
    (L.pos i) b.receiver.nonneg (copy_allowance L room)

theorem certified_free (inside : Ordinary L i T) (edge : Across L j i H)
    (outside : O ⊆ ↑(U j)) (paid : ∀ l, Bill L i (Q l) (w l))
    (room : p j + (∑ l, (m l:ℝ)*w l) ≤ Parameters.beta t D ε*p i) :
    ∃ r : ReceiverData G σ (U i) F O Q m, r.supports = T ⊔ trim F H :=
  certified inside edge (trim_le _ _) (fun _ h => mem_union_left _ (outside h))
    (fun _ h => edge.licenses (outside h)) paid room

theorem certified_full (inside : Ordinary L i T) (edge : Across L j i H)
    (outside : O ⊆ ↑(U j ∪ F)) (paid : ∀ l, Bill L i (Q l) (w l))
    (room : p j + (∑ l, (m l:ℝ)*w l) ≤ Parameters.beta t D ε*p i) :
    ∃ r : ReceiverData G σ (U i) F O Q m, r.supports = T ⊔ H :=
  certified inside edge le_rfl outside
    (fun _ h => edge.bounds.licenses (outside h)) paid room

end VTHam.Layers
end
end

section
/-!
Interpret the labelled requests as actual subsets of the vertex set.
All reference matchings and all degree and cost estimates refer to
one common choice of the supporting graphs.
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
variable {z : World G d M t q₀ D N C ε μ u} {T : Scene z ℓ b}
    {k a m l D₁ : ℕ}
namespace Scene
variable (T : Scene z ℓ b)

lemma laid : LaidOut z (polarity T.A) T.F T.g b := by
  have eq : T.U = fun r ↦ (T.g.layer r).toFinset := by
    funext r
    ext x
    rw [Set.mem_toFinset,← T.sets]
    rfl
  unfold LaidOut
  rw [← eq]
  exact T.layout

theorem obtainSamples (hℓ : 0 < ℓ) (hb : 0 < b) :
    ∃ s : Samples T.laid, Nonempty (References T.g s.J) := by
  obtain ⟨s⟩ := Samples.exists_samples T.laid hℓ hb
  exact ⟨s,s.references T.cross⟩

lemma retained {H : SimpleGraph V} (L : Retain T X S H) {x} (hx : x ∈ S) :
    x ∈ T.F := L.frozen (L.prescribed hx)

lemma on_request {x} {r : Request ℓ} (h : x ∈ T.U r) : T.g.live x := by
  exact ((T.sets r).le (show x ∈ (↑(T.U r) : Set V) from h)).1

lemma zone_away (U : Finset (Slot ℓ)) : Disjoint (T.g.zone U) (↑T.F : Set V) :=
  Set.disjoint_left.mpr fun x hx ↦ T.active x hx.1

lemma has_point {U : Finset (Slot ℓ)} (pos : 0 < U.card) : (T.g.zone U).Nonempty := by
  rw [← T.g.zone_diag pos]
  exact T.nonempty _

end Scene
end VTHam.Source
end
end

section
/-!
Use the actual sampled cores, the two sampled switch banks and the
reference matchings to open the first circuit. The graph bound is
uniform in the set of ports eventually used.
-/

namespace VTHam.Widths.Samples
noncomputable section

open SimpleGraph Exits
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
  {z : Layers.World G d M t q₀ D N C ε μ u} {σ : V → ℝ}
  {p : Placement ℓ V}
  {L : LaidOut z σ F p b} (S : Samples L)

lemma core_cuts (hℓ : 0 < ℓ) (a : Fin 15) :
    TreeCuts G (S.J (coreRequest hℓ a)) (p.zone (core ℓ a)) t := by
  rw [← core_layer hℓ p a]
  exact S.cuts _

lemma trees (hℓ : 0 < ℓ) (R : References p S.J) :
    ∃ T : Fifteen G (switchPair p) (allCores p) t,
      ∀ X, T.allowed X ≤ returnHost hℓ S.J S.Γ := by
  rw [← switch_zones]
  exact R.fifteen hℓ S.J_le S.Γ_le
    (fun a => (S.core_cuts hℓ a).support) (fun _ => le_rfl)

lemma packet_banks (hℓ : 0 < ℓ) (W : PacketScale ε)
    (hd : D ≤ ⌈1000 * q₀ / ε⌉₊) (hq : W.threshold ≤ q₀) (hm : 8 ≤ M) :
    Nonempty (Cuts.Banks G (switchHost hℓ S.Γ) (p.zone (switchLayer ℓ 0))
      (p.zone (switchLayer ℓ 1)) (packets W.C M)) :=
  banks hℓ S.pack W hd hq hm

variable {k a cap : ℕ} {A : Columns.Circuit V k}

theorem open_first (hℓ : 0 < ℓ) (R : References p S.J) (W : PacketScale ε)
    (hd : D ≤ ⌈1000*q₀/ε⌉₊) (hq : W.threshold ≤ q₀) (hm : 8 ≤ M)
    (lengths : Lengths W.C M cap a k) (hc : A.port.cap ≤ cap)
    (eligible : Front.Eligible A (p.zone (allA ℓ)) p.side) (ne : Nonempty A.X)
    (out : Disjoint A.graph.support (allCores p)) :
    ∃ T : Fifteen G (switchPair p) (allCores p) t,
      (∀ X, T.allowed X ≤ returnHost hℓ S.J S.Γ) ∧
      Nonempty (Front.Opened A (switchHost hℓ S.Γ) (crossHost hℓ S.J) T) := by
  obtain ⟨T,sub⟩ := S.trees hℓ R
  obtain ⟨bank⟩ := S.packet_banks hℓ W hd hq hm
  obtain ⟨ref⟩ := R.arrows hℓ
  have rs : crossHost hℓ S.J ≤ G := (cross_le hℓ).trans (return_le hℓ S.J_le S.Γ_le)
  have off : Disjoint (switchPair p) (allCores p) := by
    rw [← switch_zones]
    exact disjoint_zones _
  exact ⟨T,sub,Front.open_first eligible ne ref bank T rs z.start.tp off out
    (lengths.access_mono hc)⟩

end
end VTHam.Widths.Samples
end

section
/-!
For each row the layout samples the same two masks as in the bills.
The ordinary construction is independent of the auxiliary graph.
The gate construction accepts the eventual bounded-degree graph
chosen after the ordinary routes are fixed.
-/

namespace VTHam.Widths
noncomputable section

open SimpleGraph Exits
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
  {z : Layers.World G d M t q₀ D N C ε μ u} {σ : V → ℝ}
  {p : Placement ℓ V}

omit [Fintype V] in
lemma last_site (p : Placement ℓ V) (s : Bool) (i : Fin (rows ℓ s)) :
    p.layer (attach s i).val.1 = p.zone (last s i) := by
  unfold attach
  exact p.zone_diag (by rw [card_last]; decide)

omit [Fintype V] in
lemma ordinary_site (p : Placement ℓ V) (s : Bool) (i : Fin (rows ℓ s)) :
    p.layer (attach s i).val.2 = p.zone (ordinary (row s i)) := by
  unfold attach
  exact p.zone_diag (by rw [card_ordinary]; decide)

omit [Fintype V] in
lemma gate_site (p : Placement ℓ V) (i : Fin (ℓ^2)) :
    p.layer (extendGate i).val.2 = p.zone (gate i) := by
  unfold extendGate
  exact p.zone_diag (by rw [card_gate]; decide)

omit [Fintype V] in
lemma gate_source (p : Placement ℓ V) (i : Fin (ℓ^2)) :
    p.layer (extendGate i).val.1 = p.zone (ordinary (row true i)) := by
  unfold extendGate
  exact p.zone_diag (by rw [card_ordinary]; decide)

namespace Samples

variable {L : LaidOut z σ F p b} (S : Samples L)

lemma rings_at (r : Request ℓ) (T : SimpleGraph V) {Z : Set V} (site : p.layer r = Z)
    (flip : ∀ ⦃x y⦄, G.Adj x y → p.side x ≠ p.side y)
    (lo : 8 ≤ q₀.sqrt) (hi : 2 * q₀.sqrt ≤ q₀)
    (deg : ∀ x, (T.neighborSet x).ncard + 1 ≤ q₀.sqrt^10) :
    ∃ C : CyclePacking (S.Γ r) T Z M, Routing.Expands (S.Γ r) Z C.uncovered := by
  obtain ⟨P,none⟩ := pack_cycles (S.Γ r) T Z M p.side
    (fun _ _ e => flip (S.Γ_le r e)) lo hi deg
  have pack : PackingSupport G (S.Γ r) Z D M q₀ := site ▸ S.pack r
  exact ⟨P,pack.expands _ (fun _ h => h.1) none⟩

/-- Ordinary cycles and the actual list paths from the last column. -/
structure Run (s : Bool) where
  cycles : ∀ i : Fin (rows ℓ s), CyclePacking (S.Γ (attach s i).val.2)
    (S.Γ (attach s i).val.2) (p.zone (Widths.ordinary (row s i))) M
  paths : ∀ i, Exits.Ordinary G (S.K (attach s i)) (p.zone (last s i)) (cycles i)

theorem run_at (s : Bool) (flip : ∀ ⦃x y⦄, G.Adj x y → p.side x ≠ p.side y)
    (lo : 8 ≤ q₀.sqrt) (hi : 2 * q₀.sqrt ≤ q₀) (hd : 2*D+1 ≤ q₀.sqrt^10) :
    Nonempty (S.Run s) := by
  choose P ex using fun i : Fin (rows ℓ s) =>
    S.rings_at (attach s i).val.2 (S.Γ (attach s i).val.2) (ordinary_site p s i)
      flip lo hi (fun x => (Nat.succ_le_succ ((S.pack _).high x)).trans hd)
  have starts (i : Fin (rows ℓ s)) : Starts G (S.Γ (attach s i).val.2) (S.K (attach s i))
      (p.zone (last s i)) (p.zone (Widths.ordinary (row s i))) := by
    rw [← ordinary_site, ← last_site]
    exact S.starts _ (attach_ratio _ _) le_rfl
  exact ⟨P,fun i => (attach_ordinary (P i) (starts i) (ex i)).some⟩

theorem run (s : Bool) (flip : ∀ ⦃x y⦄, G.Adj x y → p.side x ≠ p.side y)
    (hq : 324 ≤ q₀) (hd : 2*D ≤ q₀^4) : Nonempty (S.Run s) :=
  S.run_at s flip (sqrt_scale hq).1 (sqrt_scale hq).2.1
    ((Nat.succ_le_succ hd).trans (sqrt_scale hq).2.2)

namespace Run

variable {S} {s : Bool} (A : S.Run s)

def packed : PackRows V (Fin (rows ℓ s)) M where
  layer i := p.zone (Widths.ordinary (row s i))
  Γ i := S.Γ (attach s i).val.2
  J i := S.Γ (attach s i).val.2
  cycles := A.cycles
  disjoint := by
    intro i j ne
    exact p.separate (Block.disjoint fun h => ne (row_inj s (by injection h)))

def attached : OrdinaryRows G A.packed where
  last i := p.zone (last s i)
  K i := S.K (attach s i)
  row := A.paths

lemma exits : (⋃ i, A.attached.last i) = p.zone (column s (Fin.last (steps ℓ))) := by
  rw [← last_union, p.zone_iUnion]
  rfl

lemma region (B : S.Run false) : B.packed.area = p.zone (allA ℓ) := by
  rw [allA,p.zone_iUnion]
  rfl

lemma cut_graph (B : S.Run false) (hℓ : 0 < ℓ) (i : Fin ℓ) :
    B.packed.Γ i ≤ cutHost hℓ S.Γ := le_iSup (fun i => S.Γ (cutRequest hℓ i)) i

lemma nonempty (hℓ : 0 < ℓ) : A.packed.covered.Nonempty := by
  let i : Fin (rows ℓ s) := ⟨0,hℓ.trans_le (rows_bounds hℓ s).1⟩
  have sub : (p.zone (last s i)).Nonempty := by
    rw [← last_site]
    obtain ⟨x,hx⟩ := L.nonempty (attach s i).val.1
    exact ⟨x,Set.mem_toFinset.mp hx⟩
  obtain ⟨x,hx⟩ := sub
  let v : p.zone (last s i) := ⟨x,hx⟩
  exact ⟨(A.paths i).path.tip v,Set.mem_iUnion.mpr ⟨i,(A.paths i).reaches ⟨v,rfl⟩⟩⟩

end Run
/-- Gate cycles and the actual extensions from the ordinary free ends. -/
structure Doors (B : S.Run true) (T : SimpleGraph V) where
  cycles : ∀ i : Fin (ℓ^2), CyclePacking (S.Γ (extendGate i).val.2) T (p.zone (gate i)) M
  paths : ∀ i, Gate G (S.K (extendGate i)) (B.paths i).free (cycles i)

theorem doors_at (B : S.Run true) (T : SimpleGraph V)
    (flip : ∀ ⦃x y⦄, G.Adj x y → p.side x ≠ p.side y)
    (lo : 8 ≤ q₀.sqrt) (hi : 2 * q₀.sqrt ≤ q₀)
    (deg : ∀ x, (T.neighborSet x).ncard + 1 ≤ q₀.sqrt^10) :
    Nonempty (S.Doors B T) := by
  choose Q ex using fun i : Fin (ℓ^2) =>
    S.rings_at (extendGate i).val.2 T (gate_site p i) flip lo hi deg
  have starts (i : Fin (ℓ^2)) : Starts G (S.Γ (extendGate i).val.2) (S.K (extendGate i))
      (B.paths i).free (p.zone (gate i)) := by
    rw [← gate_site]
    apply S.starts _ (gate_ratio _)
    rw [gate_source]
    exact (B.paths i).free_subset
  exact ⟨Q,fun i => (attach_gates (Q i) (starts i) (ex i)).some⟩

theorem doors (B : S.Run true) (T : SimpleGraph V)
    (flip : ∀ ⦃x y⦄, G.Adj x y → p.side x ≠ p.side y)
    (hq : 324 ≤ q₀) (deg : ∀ x, (T.neighborSet x).ncard ≤ q₀^4) :
    Nonempty (S.Doors B T) :=
  S.doors_at B T flip (sqrt_scale hq).1 (sqrt_scale hq).2.1
    (fun x => (Nat.succ_le_succ (deg x)).trans (sqrt_scale hq).2.2)

namespace Doors
variable {S} {B : S.Run true} {T : SimpleGraph V} (E : S.Doors B T)

def packed : PackRows V (Fin (rows ℓ true)) M where
  layer i := p.zone (gate i)
  Γ i := S.Γ (extendGate i).val.2
  J _ := T
  cycles := E.cycles
  disjoint := fun _ _ ne => p.separate (Block.disjoint fun h => ne (by injection h))

def attached : GateRows B.attached E.packed where
  K i := S.K (extendGate i)
  row := E.paths

lemma apart (A : S.Run false) : Disjoint A.packed.area E.packed.area :=
  Set.disjoint_iUnion_left.mpr fun _ => Set.disjoint_iUnion_right.mpr fun _ =>
    p.separate (Block.disjoint fun h => by cases h)

lemma inc (i : Fin (rows ℓ true)) : E.packed.Γ i ≤ G := S.Γ_le _

lemma clear : Disjoint E.packed.area (↑F : Set V) := by
  refine Set.disjoint_iUnion_left.mpr fun i => ?_
  change Fin (ℓ^2) at i
  change Disjoint (p.zone (gate i)) _
  rw [← gate_site]
  have h : Disjoint (↑(p.layer (extendGate i).val.2).toFinset : Set V) (↑F : Set V) :=
    Finset.disjoint_coe.mpr (L.dis _)
  rw [Set.coe_toFinset] at h
  exact h

end Doors
end Samples
end
end VTHam.Widths
end

section
/-! The sampler index in a Scene equals the physical set of the
corresponding request. This conversion preserves all three graphs. -/

namespace VTHam.Source.Scene
noncomputable section

open SimpleGraph Widths
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
  {z : Layers.World G d M t q₀ D N C ε μ u} {σ : V → ℝ}
  {p : Placement ℓ V}

variable (T : Scene z ℓ b)

lemma actual : T.U = fun r => (T.g.layer r).toFinset := by
  funext r
  apply Finset.coe_injective
  rw [T.sets, Set.coe_toFinset]

lemma realized : LaidOut z (Layers.Tiling.polarity T.A) T.F T.g b := by
  have h := T.layout
  rw [T.actual] at h
  exact h

variable (S : Samples T.realized)

lemma ordinary (r : Request ℓ) : Layers.Ordinary T.layout r (S.J r) := by
  have aux {U : Request ℓ → Finset V} {E : Layers.Layout z
      (Layers.Tiling.polarity T.A) T.F U (fun o => o.mass b)} (eq : U = T.U)
      (J : SimpleGraph V) (h : Layers.Ordinary E r J) :
      Layers.Ordinary T.layout r J := by subst U; exact h
  exact aux T.actual.symm _ (S.ordinary r)

lemma packing (r : Request ℓ) : Layers.Packing T.layout r (S.Γ r) := by
  have aux {U : Request ℓ → Finset V} {E : Layers.Layout z
      (Layers.Tiling.polarity T.A) T.F U (fun o => o.mass b)} (eq : U = T.U)
      (J : SimpleGraph V) (h : Layers.Packing E r J) :
      Layers.Packing T.layout r J := by subst U; exact h
  exact aux T.actual.symm _ (S.packing r)

lemma across (r : Widths.Cross ℓ) :
    Layers.Across T.layout r.val.1 r.val.2 (S.K r) := by
  have aux {U : Request ℓ → Finset V} {E : Layers.Layout z
      (Layers.Tiling.polarity T.A) T.F U (fun o => o.mass b)} (eq : U = T.U)
      (J : SimpleGraph V) (h : Layers.Across E r.val.1 r.val.2 J) :
      Layers.Across T.layout r.val.1 r.val.2 J := by subst U; exact h
  exact aux T.actual.symm _ (S.across r)

theorem supports (hℓ : 0 < ℓ) (hb : 0 < b) :
    ∃ S : Samples T.realized, Nonempty (References T.g S.J) := by
  obtain ⟨S⟩ := Samples.exists_samples T.realized hℓ hb
  exact ⟨S,S.references (fun _ _ e => T.cross e)⟩

end
end VTHam.Source.Scene
end

section
/-!
In the bipartite case every point in a full group is kept. Full
groups on opposite sides have equal total size, so their removal
does not change the difference of the two demands.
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

theorem direct (z : Setting G d M t q₀ D ℓ 1 ε μ) (hℓ : 0 < ℓ)
    (c : V → Bool) (bip : ProperSides G c)
    (dis : Disjoint X S) (hm : Target.Matching S H) (bal : Balanced G X H)
    (size : ((2*((X ∪ S).card+2)*groupSize ℓ 1 : ℕ):ℝ) ≤ μ^2*d) :
    ∃ T : Scene z ℓ 1, Nonempty (Retain T X S H) := by
  let A := colorSide c true
  obtain ⟨U,W,B⟩ := z.plain (shores bip) (X ∪ S)
  let lab := plainBlocks hℓ (by decide : 1025 ≤ 1025) B z.sm.support (fun _ ↦ rfl)
  obtain ⟨x,T,eq,ice,part⟩ := distribute (z := z) B lab rfl size
  have chosen (v) : T.g.live v ↔ v ∈ allLive U W := by
    rw [eq]
    exact plain_live _ _ B z.sm.support (fun _ ↦ rfl) x v
  have side : T.g.side = c := by
    rw [T.side,part]
    exact funext fun v ↦ faces v
  let D' := dead U W \ X
  have marked : S ⊆ D' := by
    intro v hv
    exact mem_sdiff.mpr ⟨B.frozen (mem_union_right _ hv),disjoint_right.mp dis hv⟩
  have out : D' ⊆ Xᶜ := fun _ hv ↦ mem_compl.mpr (mem_sdiff.mp hv).2
  have free : Xᶜ \ D' = allLive U W := by
    ext v
    have av : v ∈ X → v ∉ allLive U W :=
      fun h ↦ dead_iff.mp (B.frozen (mem_union_left _ h))
    simp only [D',mem_sdiff,dead_iff,mem_compl]
    tauto
  refine ⟨T,⟨D',hm,marked,?_,?_,?_⟩⟩
  · rw [ice]
    exact sdiff_subset
  · rw [side]
    apply bal.frozen hm.supported marked out bip
    rw [free]
    have fc : c = face A := funext fun v ↦ (faces v).symm
    rw [fc,upper B,lower B,B.total]
  · intro v
    have off : v ∈ allLive U W → v ∉ X :=
      fun h g ↦ dead_iff.mp (B.frozen (mem_union_left _ g)) h
    rw [chosen]
    simp only [D',mem_sdiff,dead_iff,mem_compl]
    tauto

end VTHam.Source
end
end

section
/-!
The common permutations on a block and its reflection keep exactly
one of the two lifts of each free vertex. The number of original
free vertices is even since the block size is even.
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

variable {U : Finset (Finset (V ⊕ V))}

def freeSet (G : SimpleGraph V) (U : Finset (Finset (V ⊕ V))) :=
  univ.filter (fun x : V ↦ Sum.inl x ∈ allLive U (mirror G U))

lemma freeSet_iff (G : SimpleGraph V) (U : Finset (Finset (V ⊕ V))) (y : V ⊕ V) :
    projectSide y ∈ freeSet G U ↔ y ∈ allLive U (mirror G U) := by
  simp only [freeSet,mem_filter,mem_univ,true_and]
  cases y with
  | inl x => rfl
  | inr x => exact reflected G U x

lemma reflect_excluded (G : SimpleGraph V) (U : Finset (Finset (V ⊕ V))) (y : V ⊕ V) :
    y ∈ dead U (mirror G U) ↔ projectSide y ∉ freeSet G U := by
  rw [freeSet_iff]
  exact dead_iff

variable {z : Setting G.bipartiteDoubleCover d M t q₀ D ℓ 2 ε μ}
  {F' : Finset (V ⊕ V)}
  (B : BoardFor z (leftSide V) F' U (mirror G U) (doubleSwap G))

def opposite {Y : Type} [Fintype Y] (R : Finset Y) := Rᶜ

lemma mem_opposite {Y : Type} [Fintype Y] {x : Y} {R : Finset Y} :
    x ∈ opposite R ↔ x ∉ R := mem_compl

lemma carry_left (G : SimpleGraph V) :
    carry (doubleSwap G) (leftSide V) = opposite (leftSide V) := by
  ext x
  rw [reflecting,mem_compl,mem_opposite]

include B in
lemma count_free : (freeSet G U).card = U.card * groupSize ℓ 2 := by
  refine Eq.trans ?_ B.first.size
  apply Finset.card_bij (fun x _ ↦ Sum.inl x)
  · intro x hx
    have h := (mem_filter.mp hx).2
    rw [part] at h
    exact h.resolve_right fun m ↦ mem_opposite.mp (B.right m) (left_in x)
  · exact fun _ _ _ _ h ↦ Sum.inl.inj h
  · rintro (x|x) hx
    · exact ⟨x,mem_filter.mpr ⟨mem_univ _,part.mpr (.inl hx)⟩,rfl⟩
    · exact (right_out x (B.left hx)).elim

include B in
lemma even_free : Even (freeSet G U).card := by
  rw [count_free B,groupSize,Widths.blockSize,card_label,denom]
  exact ⟨U.card * (1025 * Fintype.card (Slot ℓ)),by ring⟩

theorem double (z : Setting G.bipartiteDoubleCover d M t q₀ D ℓ 2 ε μ)
    (hℓ : 0 < ℓ) (dis : Disjoint X S) (hm : Target.Matching S H)
    (hn : ¬G.IsBipartite) (mark : Target.Marked G X H)
    (size : ((2*((bothCopies (X ∪ S)).card+2)*groupSize ℓ 2 : ℕ):ℝ) ≤ μ^2*d) :
    ∃ (T : Scene z ℓ 2) (c : V → Bool), Nonempty
      (Retain T (liftDeleted (pickSide c) X) (S.map (pickSide c)) (H.map (pickSide c))) := by
  obtain ⟨U,B⟩ := z.mirror (shores (side_double G)) (doubleSwap G)
    (carry_left G) (not_adjacent G) _ (stationary G (X ∪ S))
  let lab := doubleBlocks hℓ (by decide : 1025 ≤ 1025) B z.sm.support
  obtain ⟨x,T,eq,ice,part⟩ := distribute (z := z) B lab rfl size
  have blocked (v) (hv : v ∈ X ∪ S) : v ∉ freeSet G U := by
    have e : Sum.inl v ∈ bothCopies (X ∪ S) := (copied _ _).mpr hv
    exact (reflect_excluded G U (.inl v)).mp (B.frozen e)
  refine ⟨T,chooseLift T dis hm hn mark blocked (even_free (z := z) B) ?_ ?_ ?_⟩
  · rw [T.side,part]
    exact funext fun y ↦ faces y
  · rw [ice]
    exact reflect_excluded G U
  · intro v hv
    rw [eq]
    have h := (mem_filter.mp hv).2
    exact double_live hℓ _ B z.sm.support x (left_in v) (right_out v)
      h ((reflected G U v).mp h)

#print axioms double

end VTHam.Source
end
end

section
/-!
# The two complete inputs to the ordinary-bit construction

All rows here have their original indices. In B the output graph T
contains every traversed gate edge as part of its actual extension.
The only postponed choices are supplied by the loom.
-/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks Exits
open Cancel
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {ℓ n a k d t : ℕ}
    {p : Widths.Placement ℓ V} {G J P : SimpleGraph V} {σ : V → ℝ}
    {I S : Set V} {Q B : PackRows V (Fin (ℓ^2)) n} {o : OrdinaryRows G B}
    {A : PackRows V (Fin ℓ) n} {u : OrdinaryRows G A}
    {h : 0 < ℓ} {M : Fin (ℓ^2) → D → SimpleGraph V}

/-- For A the preselected auxiliary graph includes the gates' packing
graphs, both states of the ordinary cycles, the chords of the last
attachments, the first matching and the supports of the receivers. -/
theorem firstTable (large : 2 ≤ ℓ) (loc : Placed p false u) (q : Gates p Q)
    (F : GateRows o Q) (data : FirstData p h σ M u Q J)
    (joint : ∀ i, Q.J i = J) (gate : ∀ i, Q.Γ i ≤ J)
    (ordinary : ∀ i, (A.cycles i).graph ≤ J)
    (loom : Loom p false G J a k t d) (room : 3 ≤ d)
    (nums : Numbers (2*count ℓ) (ℓ-1) a k t)
    (small : 2 * (Nat.log 2 n + 2) ≤ 2^(2*a)) :
    ∃ K ≤ G, ∃ w : Weave (port p false) (F.first A (q.separate loc)).turns Subtype.val
      G K (territory p false A F.aPoints ∅) (2*count ℓ) k,
      w.H.support = area p false := by
  have fixed := firstFixed large loc q F data
  have outer : footprint p false A F.aPoints ∅ ⊆ boundary p false ∪ {x | outside p false x} :=
    loc.foot (q.part F) (Set.empty_subset _)
  let off := q.separate loc
  have known (w : GateRows.AName A Q → Bool) :
      A.movable.graph (w ∘ Sum.inl) ⊔ F.aPairs ≤ J := by
    apply sup_le
    · intro x y e
      obtain ⟨i,hi⟩ := A.movable_edges _ e
      exact ordinary i hi
    · apply iSup_le
      intro i x y e
      exact gate i ((Q.cycles i).selected_le _ e.1)
  have got := weave large fixed outer Subtype.val_injective
    (F.first_endpoints A off) (F.first_fixed A off) (F.first_marked A off) known
    loom room nums (F.first_thin A off joint small)
  erw [full (p := p) (s := false) (P := A) (Z := F.aPoints) (I := ∅) h] at got
  obtain ⟨K,_,sub,w,eq⟩ := got
  exact ⟨K,sub,w,eq⟩

/-- Only ordinary names occur in B, so the metric constraint on gate
names disappears. The compressed graph still has degree at most three. -/
theorem secondTable (large : 2 ≤ ℓ) (loc : Placed p true o) (q : Gates p Q)
    (F : GateRows o Q) (data : SecondData p h σ M F)
    (away : S ⊆ margin p) (out : I ⊆ margin p)
    (start : Ready (rank p true) (2*count ℓ) ⊥ P (guarded G P S) ⊤
      (first p true ∪ I) (first p true) ∅)
    (loom : Loom p true G ⊤ a k t d) (room : 3 ≤ d)
    (nums : Numbers (2*count ℓ) (ℓ-1) a k t)
    (small : 2 * (Nat.log 2 n + 2) ≤ 2^(2*a)) :
    ∃ K, F.extensions ≤ K ∧ K ≤ G ⊔ P ∧
      (∀ x ∈ S, ∀ y ∈ S, K.Adj x y ↔ P.Adj x y) ∧
      ∃ w : Weave (port p true) B.movable.turns Subtype.val
        G K (territory p true B (Q.area \ F.aPoints) I) (2*count ℓ) k,
        w.H.support = area p true := by
  have fixed := secondFixed large loc q F data away out start
  have outer := loc.foot (q.assigned F) out
  rw [Gates.split] at outer
  have got := weave large fixed outer Subtype.val_injective
    B.second_endpoints B.second_fixed B.movable.marked (fun _ => le_top)
    loom room nums (B.thin ⊤ small)
  erw [full (p := p) (s := true) (P := B) (Z := Q.area \ F.aPoints) (I := I) h] at got
  obtain ⟨K,sub,ok,w,eq⟩ := got
  exact ⟨K,le_sup_right.trans sub,guarded_allowed ok,fun _ hx _ hy =>
    guarded_exact ok (le_sup_left.trans sub) hx hy,w,eq⟩

end VTHam.Join.Coordinates
end
end

section
/-!
Constants chosen before the input graph. Choose the support degree t
first, then the packing threshold and only then the number of
columns. The incidence allowance in the metric is absolute.
-/
noncomputable section
open Filter
open scoped Classical
namespace VTHam.Scale
open Layers Parameters Widths Records

def bound : ℕ := 32000

structure Fixed where
  t : ℕ
  ε : ℝ
  q₀ : ℕ
  D : ℕ
  ℓ : ℕ
  start : Start t q₀ D ε
  size : Sized (beta t D ε) ℓ
  packets : PacketScale ε
  enough : packets.threshold ≤ q₀
  packing : D ≤ ⌈1000*q₀/ε⌉₊
  records : 2 * Network.factor bound ≤ t
  height : 8 ≤ q₀.sqrt
  fit : 2*q₀.sqrt ≤ q₀
  degree : 100000 * (2*D + 2*t + 2*t^32 + 10) + 1 ≤ q₀.sqrt^10

lemma exists_fixed : Nonempty Fixed := by
  obtain ⟨t,large,room⟩ :=
    (eventually_large.and (eventually_ge_atTop (2*Network.factor bound))).exists
  have qp := large.positive
  let ε := (Parameters.q t)^8/8
  have ep : 0 < ε := by unfold ε; positivity
  have es : 8*ε ≤ (Parameters.q t)^8 := by unfold ε; linarith
  have eh : ε ≤ 1/2 := by
    have h : Parameters.q t ≤ 1 := large.tiny.trans (by norm_num)
    have le := pow_le_one₀ qp.le h (n := 8)
    unfold ε
    linarith
  obtain ⟨pack⟩ := packet_scale ep
  obtain ⟨q,hq,h⟩ := choose_degree ep t (t^32) 100000 (pack.threshold+t)
  obtain ⟨height,fit,deg,top⟩ := h q le_rfl
  let D := D₀ ε q
  have qpos : 0 < q := large.tp.trans (by omega)
  have low : 1000*(q:ℝ) ≤ ε*D := by
    rw [mul_comm ε]
    exact (div_le_iff₀ ep).mp (Nat.le_ceil (1000*(q:ℝ)/ε))
  have ge : t ≤ D := by
    have ht : (t:ℝ) ≤ q := by exact_mod_cast (show t ≤ q by omega)
    have bound := mul_le_mul_of_nonneg_right eh (Nat.cast_nonneg (α := ℝ) D)
    have hn := Nat.cast_nonneg (α := ℝ) q
    have : (t:ℝ) ≤ D := by linarith only [ht,low,bound,hn]
    exact_mod_cast this
  have start : Start t q D ε := ⟨large,ep,es,eh,qpos,low,ge⟩
  obtain ⟨ℓ,_,size⟩ := choose_length start.pos 322
  exact ⟨⟨t,ε,q,D,ℓ,start,size,pack,by omega,le_rfl,room,height,fit,
    (Nat.add_le_add_right deg 1).trans top⟩⟩

namespace Fixed
variable (c : Fixed)
lemma positive : 0 < c.ℓ := c.size.pos
lemma spacing : 321 ≤ c.ℓ-1 := by have := c.size.length; omega
def cap := 2 * (c.ℓ^2+1)
lemma cap_pos : 1 ≤ c.cap := by unfold cap; omega
end Fixed

end VTHam.Scale
end
end

section
/-!
# The return supports at column zero of B

All supports are those of the simultaneous bundle. In particular the
only packing graphs in the cost are those on the two switch layers and
the ordinary supply layers of A.
-/
noncomputable section
open Finset SimpleGraph
open scoped Classical
open VTHam.Widths VTHam.Join.Cancel

namespace VTHam.Layers.Tables

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ} {F : Finset V} {σ : V → ℝ}
  {z : World G d M t q₀ D N C ε μ u} {p : Widths.Placement ℓ V}
  {L : LaidOut z σ F p b} (B : Samples L)
  (r : Sized (Parameters.beta t D ε) ℓ) (hb : 0 < b)


lemma related {i j : Request ℓ} (h : i.Apart j) :
    Related (fun v => (p.layer v).toFinset) (fun x => x.mass b) i j := by
  left
  rw [← Finset.disjoint_coe,Set.coe_toFinset,Set.coe_toFinset]
  exact p.apart h

def join (a : Widths.Cross ℓ) := trim F (B.K a)

lemma join_le (a : Widths.Cross ℓ) : join B a ≤ G :=
  (trim_le _ _).trans (B.K_le a)

lemma join_bill (i : Request ℓ) (e : Widths.Cross ℓ)
    (l : i.Apart e.val.1) (h : i.Apart e.val.2) :
    Bill L i (join B e) (e.val.2.mass b) :=
  Bill.mono (L := L) ((B.across e).bill (related l) (related h)) (trim_le _ _)

lemma reserve_left {S : Finset (Slot ℓ)} (inc : S ⊆ reserve ℓ) :
    Disjoint (column (ℓ := ℓ) true 0) S :=
  (reserve_column true _).symm.mono_right inc

lemma zero_switch (i : Fin 2) : Disjoint (column (ℓ := ℓ) true 0) (switchLayer ℓ i) :=
  Block.disjoint (by intro h; cases h)

lemma zero_all : Disjoint (column (ℓ := ℓ) true 0) (allA ℓ) := by
  refine disjoint_left.mpr fun x a b => ?_
  obtain ⟨i,h⟩ := mem_allA.mp b
  have m : owner x = .column true 0 := Block.mem_cells.mp a
  cases m.symm.trans h

lemma zero_core (a : Fin 15) : Disjoint (column (ℓ := ℓ) true 0) (core ℓ a) := by
  refine reserve_left ?_
  intro x h
  obtain ⟨i,k⟩ := mem_core.mp h
  exact mem_reserve.mpr (Or.inr ⟨a,i,k⟩)

lemma zero_tree (a : Fin 15) (i : Fin 64) :
    Disjoint (column (ℓ := ℓ) true 0) (treeLayer ℓ a i) :=
  Block.disjoint (by intro h; cases h)

lemma zero_switches : Disjoint (column (ℓ := ℓ) true 0) (switches ℓ) :=
  reserve_left subset_union_left

lemma zero_ordinary (i : Row ℓ) : Disjoint (column (ℓ := ℓ) true 0) (ordinary i) :=
  Block.disjoint (by intro h; cases h)

lemma zero_return (j : ReturnIndex ℓ) :
    ((returnAt r).val.2).Apart (returnRequest r.pos j) := by
  intro o
  have eq : (returnAt r).val.2.slots o = column true 0 := by cases o <;> rfl
  rw [eq]
  rcases j with a|a|a|⟨a,i,x⟩|⟨a,x⟩|i
  · cases o <;> exact zero_switch _
  · cases o <;> exact zero_tree _ _
  · cases o <;> exact zero_core _
  · cases i with
    | none =>
      rw [returnRequest,acrossTree,startTree,Request.slots_opposite]
      split
      · exact zero_switches
      exact zero_tree _ _
    | some j =>
      rw [returnRequest,acrossTree,nextTree,Request.slots_opposite]
      split <;> exact zero_tree _ _
  · rw [returnRequest,toSwitch,Request.slots_opposite]
    split
    · exact zero_all
    exact zero_switch _
  cases o <;> exact zero_ordinary _

lemma return_bill (j : ReturnIndex ℓ) :
    Bill L (returnAt r).val.2 (returnSupport r.pos B.J B.Γ j)
      ((returnRequest r.pos j).mass b) := by
  intro x y a c f
  have rel := related (p := p) (b := b) (zero_return r j)
  have ordinary := (B.ordinary _).bill rel f
  have packing := (B.packing _).bill rel f
  rcases j with ⟨i,_|_⟩|a|a|j|j|i
  · exact ordinary
  · exact packing
  · exact ordinary
  · exact ordinary
  · exact ordinary
  · exact ordinary
  exact packing

lemma zero_zone (p : Widths.Placement ℓ V) :
    p.layer (returnAt r).val.2 = p.zone (column true 0) :=
  p.zone_diag (returnAt r).val.2.property.1

lemma exterior_return (p : Widths.Placement ℓ V) :
    p.layer (returnAt r).val.1 = p.zone (reserve ℓ) :=
  p.zone_diag (returnAt r).val.1.property.1

set_option maxHeartbeats 1600000 in
include hb in
theorem return_receiver {m : ReturnIndex ℓ → ℕ} (mul : ∀ j, m j ≤ 4)
    {I : Set V} (free : I ⊆ p.zone (reserve ℓ)) {W : Finset V} (frozen : W ⊆ F) :
    ∃ a : ReceiverData G σ (p.layer (returnAt r).val.2).toFinset F
        (I ∪ (↑W : Set V)) (returnSupport r.pos B.J B.Γ) m,
      a.supports = B.J (returnAt r).val.2 ⊔ B.K (returnAt r) := by
  have outside : I ∪ (↑W : Set V) ⊆
      (↑((p.layer (returnAt r).val.1).toFinset ∪ F) : Set V) := by
    rw [Finset.coe_union,Set.coe_toFinset,exterior_return r p]
    exact Set.union_subset_union free (Finset.coe_subset.mpr frozen)
  exact certified_full (L := L) (i := (returnAt r).val.2) (j := (returnAt r).val.1)
    (m := m) (w := fun j => (returnRequest r.pos j).mass b)
    (Q := returnSupport r.pos B.J B.Γ) (B.ordinary (returnAt r).val.2) (B.across (returnAt r)) outside
    (return_bill B r) (return_budget r hb (q := fun j => (returnRequest r.pos j).mass b)
      mul (fun _ => le_rfl))

end VTHam.Layers.Tables
end
end

section
/-!
A single metric for all choices made after the ordinary rows.
The bound is independent of the number of rows. Each vertex
belongs to at most one ordinary packing layer of A and at most
one gate packing layer.
-/
noncomputable section
open SimpleGraph
open scoped Classical
namespace VTHam.Scale
open Widths

variable {V : Type} [Fintype V] {G : SimpleGraph V}
    {F : Finset V} {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
    {z : Layers.World G d M t q₀ D N C ε μ u} {σ : V → ℝ}
    {p : Placement ℓ V} {L : LaidOut z σ F p b}

omit [Fintype V] in
lemma sum_degree (E H : SimpleGraph V) (x : V) :
    ((E ⊔ H).neighborSet x).ncard ≤
      (E.neighborSet x).ncard + (H.neighborSet x).ncard := by
  rw [neighborSet_sup]
  exact Set.ncard_union_le _ _

lemma disjoint_degree {I : Type} {Z : I → Set V} (R : I → SimpleGraph V)
    (separate : ∀ ⦃i j⦄, i ≠ j → Disjoint (Z i) (Z j))
    (inside : ∀ i, ∀ ⦃x y⦄, (R i).Adj x y → x ∈ Z i)
    (bound : ∀ i x, ((R i).neighborSet x).ncard ≤ D) (x : V) :
    ((⨆ i, R i).neighborSet x).ncard ≤ D := by
  by_cases h : ∃ i, x ∈ Z i
  · obtain ⟨i,hx⟩ := h
    apply le_trans _ (bound i x)
    refine Set.ncard_le_ncard ?_
    intro y e
    obtain ⟨j,ej⟩ := iSup_adj.mp e
    have eq : i = j := Classical.byContradiction fun ne =>
      Set.disjoint_left.mp (separate ne) hx (inside _ ej)
    subst j
    exact ej
  · have empty : (⨆ i, R i).neighborSet x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y e
      obtain ⟨i,ei⟩ := iSup_adj.mp e
      exact h ⟨i,inside i ei⟩
    simp [empty]

variable (s : Samples L)

def gates := ⨆ i : Fin (ℓ^2), s.Γ (extendGate i).val.2
def ordinary := ⨆ i : Fin (rows ℓ false), s.Γ (attach false i).val.2

lemma gate_bound (x : V) : ((gates s).neighborSet x).ncard ≤ 2*D := by
  refine disjoint_degree (Z := fun i => p.zone (gate i)) _ ?_ ?_
    (fun _ => (s.pack _).high) x
  · intro i j ne
    exact p.separate (Block.disjoint fun h => ne (by injection h))
  · intro i v w e
    rw [← gate_site]
    exact (s.pack _).inside e

lemma ordinary_bound (x : V) : ((ordinary s).neighborSet x).ncard ≤ 2*D := by
  refine disjoint_degree
    (Z := fun i : Fin (rows ℓ false) => p.zone (Widths.ordinary (row false i)))
    _ ?_ ?_ (fun _ => (s.pack _).high) x
  · intro i j ne
    exact p.separate (Block.disjoint fun h => ne (row_inj false (by injection h)))
  · intro i v w e
    rw [← ordinary_site]
    exact (s.pack _).inside e

def metric (Q H : SimpleGraph V) := (Q ⊔ H) ⊔ (ordinary s ⊔ gates s)

lemma metric_bound {Q H : SimpleGraph V}
    (straight : ∀ x, (Q.neighborSet x).ncard ≤ 4*t^32)
    (chords : ∀ x, (H.neighborSet x).ncard ≤ 8*t+4)
    (big : 100000 * (2*D+2*t+2*t^32+10)+1 ≤ q₀.sqrt^10)
    (x : V) : ((metric s Q H).neighborSet x).ncard + 1 ≤ q₀.sqrt^10 := by
  have e := (sum_degree Q H x).trans (Nat.add_le_add (straight x) (chords x))
  have r := (sum_degree _ _ x).trans (Nat.add_le_add (ordinary_bound s x) (gate_bound s x))
  have m : ((metric s Q H).neighborSet x).ncard ≤ (4*t^32+(8*t+4))+(2*D+2*D) :=
    (sum_degree _ _ x).trans (Nat.add_le_add e r)
  omega

lemma gate_sub (Q H : SimpleGraph V) (i : Fin (ℓ^2)) :
    s.Γ (extendGate i).val.2 ≤ metric s Q H :=
  (le_iSup (fun i => s.Γ (extendGate i).val.2) i).trans
    (le_sup_right.trans le_sup_right)

lemma ordinary_sub (Q H : SimpleGraph V) (A : s.Run false) (i : Fin (rows ℓ false)) :
    (A.packed.cycles i).graph ≤ metric s Q H :=
  (A.cycles i).graph_le.trans ((le_iSup (fun i => s.Γ (attach false i).val.2) i).trans
    (le_sup_left.trans le_sup_right))

#print axioms metric_bound
end VTHam.Scale
end
end

section
/-!
The first circuit determines the cut edges, hence the exact reserve
left to the second circuit. All four terms in the reserve estimate use
the chosen samples of this same placement.
-/

noncomputable section
open scoped Classical
open SimpleGraph

namespace VTHam.Widths.Samples
open Exits Join.Cancel

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
  {z : Layers.World G d M t q₀ D N C ε μ u} {σ : V → ℝ}
  {p : Placement ℓ V}
  {L : LaidOut z σ F p b} {S : Samples L}
  {s : Bool} {T K : SimpleGraph V} {Y : Set V}
  {B : S.Run true} (E : S.Doors B T) (A : S.Run false)
  {I : Type} {cap a k : ℕ}

lemma Run.inc (B : S.Run s) (i : Fin (rows ℓ s)) : B.packed.Γ i ≤ G :=
  S.Γ_le _

lemma Run.clear (B : S.Run s) : Disjoint B.packed.area (↑F : Set V) := by
  refine Set.disjoint_iUnion_left.mpr fun i => ?_
  change Disjoint (p.zone (Widths.ordinary (row s i))) _
  rw [← ordinary_site]
  have h : Disjoint (↑(p.layer (attach s i).val.2).toFinset : Set V) (↑F : Set V) :=
    Finset.disjoint_coe.mpr (L.dis _)
  rw [Set.coe_toFinset] at h
  exact h

variable [DecidableEq V]
  (w : Front.First E.attached A.packed (E.apart A) I G K Y cap k)

abbrev circuit := Front.firstCircuit E.attached A.packed (E.apart A) w

omit [DecidableEq V] in
lemma paid_cut (hℓ : 0 < ℓ) {H : SimpleGraph V}
    (cut : Front.Ordinary (circuit E A w) H) : H ≤ returnHost hℓ S.J S.Γ := by
  apply le_trans _ (cut_le hℓ)
  intro x y e
  obtain ⟨i,hi,rfl,rfl⟩ := cut e
  exact A.packed.selected_sub (A.cut_graph hℓ) (w.w ∘ Sum.inl)
    (E.attached.ordinary_edge A.packed (E.apart A) w.w i hi)

theorem open_paid (hℓ : 0 < ℓ) (R : References p S.J) (W : PacketScale ε)
    (hd : D ≤ ⌈1000*q₀/ε⌉₊) (hq : W.threshold ≤ q₀) (hm : 8 ≤ M)
    (lengths : Lengths W.C M cap a k)
    (flip : ∀ ⦃x y⦄, G.Adj x y → p.side x ≠ p.side y)
    (sign : Join.Cancel.Cross σ G)
    (out : Disjoint Y (p.zone (reserve ℓ))) :
    ∃ (P : Fifteen G (switchPair p) (allCores p) t)
      (o : Front.Opened (circuit E A w) (switchHost hℓ S.Γ) (crossHost hℓ S.J) P),
      Paid (Join.Cancel.signed σ (fun v => 2 * mass o.rest v))
        (returnSupport hℓ S.J S.Γ) (fun _ => 4) := by
  have elig : Front.Eligible (circuit E A w) (p.zone (allA ℓ)) p.side := by
    rw [← A.region]
    exact Front.eligible E.attached A.packed (E.apart A) w A.inc flip
  have ne := Front.nonempty E.attached A.packed (E.apart A) w (A.nonempty hℓ)
  have hc : (circuit E A w).port.cap ≤ cap := w.eq.le
  have clear : Disjoint (circuit E A w).graph.support (switchPair p ∪ allCores p) := by
    rw [circuit,Front.first_cover E.attached A.packed (E.apart A) w,
      ← switch_zones,← reserve_zone]
    exact out
  obtain ⟨P,sub,⟨o⟩⟩ := S.open_first hℓ R W hd hq hm lengths hc elig ne
    (clear.mono_right Set.subset_union_right)
  have val : valency (R.red hℓ) = mass (switchPair p ∪ allCores p) := by
    rw [← switch_zones]
    exact R.red_degree hℓ
  have cross : Join.Cancel.Cross σ (returnHost hℓ S.J S.Γ) :=
    fun _ _ e => sign (return_le hℓ S.J_le S.Γ_le e)
  exact ⟨P,o,wired_paid o.approach o.wired val o.valency (clear.symm.mono_right o.subset)
    cross (R.red_le hℓ) (paid_cut E A w hℓ o.ordinary) (cross_le hℓ) (switch_le hℓ) (sub _)⟩

end VTHam.Widths.Samples

namespace VTHam.Source.Scene

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
  {z : Layers.World G d M t q₀ D N C ε μ u} {σ : V → ℝ}


lemma cross_sign (T : Scene z ℓ b) : Join.Cancel.Cross (Layers.Tiling.polarity T.A) G := by
  intro x y e
  rw [T.sign,T.sign]
  have h := T.cross e
  cases hx : T.g.side x <;> cases hy : T.g.side y <;> simp_all <;> norm_num

end VTHam.Source.Scene
end
end

section
/-!
Integer lengths selected after M is known. All uses of the length
bounds, including the number of distinct labelled edges allowed in
the final test, are recorded here.
-/
noncomputable section
namespace VTHam.Scale
open Widths Layers

structure LengthData (c : Fixed) (b M : ℕ) where
  a : ℕ
  k : ℕ
  l : ℕ
  m : ℕ
  enough : 8 ≤ M
  lengths : Lengths c.packets.C M c.cap a k
  columns : Columns.Numbers c.cap (c.ℓ-1) a k l
  room : Records.Pool.Room c.t bound m l
  small : 2*(m : ℝ) < M*(Parameters.q c.t)^4*unitWidth c.ℓ b

namespace Fixed
variable (c : Fixed) {b : ℕ}

theorem length_range (hb : 0 < b) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → Nonempty (LengthData c b M) := by
  obtain ⟨m₀,scale⟩ := large_lengths c.packets.C c.cap
  let p := (Parameters.q c.t)^4 * unitWidth c.ℓ b
  have hp : 0 < p := mul_pos (pow_pos c.start.positive _) (unitWidth_pos c.positive hb)
  obtain ⟨e,he⟩ := exists_nat_gt (2/p)
  let i := 161 + c.cap + 8*weight bound c.t c.cap (c.ℓ-1) e
  refine ⟨max m₀ (2^(2^i)),?_⟩
  intro M hM
  obtain ⟨me,gate⟩ := scale M (le_trans (le_max_left _ _) hM)
  obtain ⟨n,hin,lower,upper⟩ := octave (le_trans (le_max_right _ _) hM)
  have much : 161 ≤ n ∧ c.cap ≤ n ∧ 8*weight bound c.t c.cap (c.ℓ-1) e ≤ n := by
    unfold i at hin
    omega
  let a := n+1
  let k := 2^(10*a)
  let l := load c.cap (c.ℓ-1) a
  let m := volume bound c.t l
  have ha : Real.log M/25 ≤ (2:ℝ)^a := log_le (by omega) upper
  have hk : (Real.log M/25)^10 ≤ (k:ℝ) := by
    have hg : 0 ≤ Real.log M/25 :=
      (show (0:ℝ) ≤ 204 by norm_num).trans ((le_max_left _ _).trans gate)
    have h' := pow_le_pow_left₀ hg ha 10
    unfold k
    push_cast
    rwa [Nat.mul_comm 10, pow_mul]
  have high : k ≤ 2^(11*a) := Nat.pow_le_pow_right (by decide) (by omega)
  have low : a ≤ k := (self_le_two_pow a).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have test := space (n := n) ((div_lt_iff₀ hp).mp he) (by omega) much.2.2 lower
  refine ⟨⟨a,k,l,m,me,length_checks c.packets.pos me gate ha hk,
    ⟨c.spacing,by unfold a; omega,by unfold a; omega,low,high,le_refl _⟩,
    ⟨c.start.tp,le_rfl,c.records,le_refl _⟩,?_⟩⟩
  rw [mul_assoc (M:ℝ)]
  exact test

end Fixed
end VTHam.Scale
end
end

section
/-!
# Absorbing the unused reserve at column zero of B

The retained graph and all signs are those of the initial scene. The
only remaining charge in this step is for the unfrozen unused reserve.
-/
set_option maxHeartbeats 1200000
noncomputable section
open Finset SimpleGraph
open scoped Classical
open VTHam.Widths VTHam.Join.Cancel VTHam.Source

namespace VTHam.Layers.Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G Q : SimpleGraph V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ} {X S : Finset V}
  {z : World G d M t q₀ D N C ε μ u} {T : Scene z ℓ b}
  (B : Samples T.laid) (r : Sized (Parameters.beta t D ε) ℓ) (hb : 0 < b)

include hb in
theorem close (R : Retain T X S Q)
    {m : ReturnIndex ℓ → ℕ} (mul : ∀ j, m j ≤ 4)
    {I : Set V} (free : I ⊆ T.g.zone (reserve ℓ))
    (pay : Paid (signed (Tiling.polarity T.A) (fun v => 2 * mass I v))
      (returnSupport r.pos B.J B.Γ) m)
    {w : V → ℕ} {c : ℕ}
    (high : ∀ x ∈ T.g.zone (column true 0), c ≤ w x + w x) :
    Ready w c ⊥ Q (guarded G Q (↑S : Set V)) ⊤
      (T.g.zone (column true 0) ∪ (I ∪ ↑R.W)) (T.g.zone (column true 0)) ∅ := by
  obtain ⟨a,_⟩ := return_receiver B r hb mul free R.frozen
  have sep := (T.zone_away _).mono free (Finset.coe_subset.mpr R.frozen)
  have eq : (↑(T.g.layer (returnAt r).val.2).toFinset : Set V) =
      T.g.zone (column true 0) := by rw [Set.coe_toFinset,zero_zone r]
  rw [← eq] at high ⊢
  exact Ready.absorbed a pay sep R.frozen R.balance
    (fun x _ => T.sign x) R.matching R.prescribed high

end VTHam.Layers.Tables
end
end

section
/-!
# The seven insertion costs

Rows absent from table A carry zero ordinary costs. The extension to a
gate is only used in table B. The two preselected receivers for each
step use exactly the same family in their cut certificates.
-/

set_option maxHeartbeats 1200000
noncomputable section
open Finset SimpleGraph
open scoped Classical
open VTHam.Widths VTHam.Join.Cancel

namespace VTHam.Layers.Tables

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ} {F : Finset V} {σ : V → ℝ}
  {z : World G d M t q₀ D N C ε μ u} {p : Widths.Placement ℓ V}
  {L : LaidOut z σ F p b} (B : Samples L)
  (r : Sized (Parameters.beta t D ε) ℓ) (hb : 0 < b)


open VTHam.Join.Coordinates

def optional (s : Bool) (i : Fin (ℓ^2)) (f : Fin (rows ℓ s) → SimpleGraph V) :=
  if h : i.val < rows ℓ s then f ⟨i.val,h⟩ else ⊥

def seven (s : Bool) (i : Fin (ℓ^2)) (a : InsertionIndex) : SimpleGraph V :=
  match a.val with
  | 0 => optional s i fun x => B.J (attach s x).val.1
  | 1 => optional s i fun x => B.J (attach s x).val.2
  | 2 => optional s i fun x => B.Γ (attach s x).val.2
  | 3 => optional s i fun x => B.K (attach s x)
  | 4 => B.Γ (extendGate i).val.2
  | 5 => B.J (extendGate i).val.2
  | _ => if s then B.K (extendGate i) else ⊥

variable (s : Bool) (i : Fin (ℓ^2)) (o : Bool)

lemma step_y (h : 0 < ℓ) (x : Fin (rows ℓ s)) :
    (step h s (insertion h i,o)).Apart (attach s x).val.1 := by
  intro a
  have eq : (attach s x).val.1.slots a = last s x := by cases a <;> rfl
  rw [eq,step,Request.slots_opposite]
  have d := disjoint_union_left.mp (last_outside h s i x).symm
  split
  · exact d.1
  exact d.2

lemma step_ordinary (h : 0 < ℓ) (x : Fin (rows ℓ s)) :
    (step h s (insertion h i,o)).Apart (attach s x).val.2 := by
  intro a
  have eq : (attach s x).val.2.slots a = ordinary (row s x) := by cases a <;> rfl
  rw [eq,step,Request.slots_opposite]
  split <;> exact Block.disjoint (by intro e; cases e)

lemma step_gate (h : 0 < ℓ) :
    (step h s (insertion h i,o)).Apart (extendGate i).val.2 := by
  intro a
  have eq : (extendGate i).val.2.slots a = gate i := by cases a <;> rfl
  rw [eq,step,Request.slots_opposite]
  split <;> exact Block.disjoint (by intro e; cases e)

lemma ordinary_cap (hℓ : 0 < ℓ) (hb : 0 < b) (x : Fin (rows ℓ s)) :
    (attach s x).val.2.mass b ≤ gateWidth ℓ b := by
  change width b (ordinary (row s x)) ≤ _
  rw [ordinary_mass,gateWidth]
  exact mul_le_mul_of_nonneg_right (by norm_num [Widths.h]) (unitWidth_pos hℓ hb).le

lemma gate_price (i : Fin (ℓ^2)) :
    (extendGate i).val.2.mass b = gateWidth ℓ b := by
  change width b (gate i) = _
  rw [width,card_gate,gateWidth,Nat.cast_pow]

structure Safe (L : LaidOut z σ F p b) (r : Sized (Parameters.beta t D ε) ℓ) (s : Bool) (i : Fin (ℓ^2)) (o : Bool) (H : SimpleGraph V) : Prop where
  inside : H ≤ G
  price : Bill L (insertAt r s i o).val.2 H (gateWidth ℓ b)

include hb in
lemma no_row : Safe L r s i o ⊥ := by
  refine ⟨bot_le,Bill.empty L _ ?_⟩
  have hu := unitWidth_pos r.pos hb
  unfold gateWidth
  positivity

include hb in
lemma on_row (f : Fin (rows ℓ s) → SimpleGraph V)
    (hf : ∀ x, Safe L r s i o (f x)) : Safe L r s i o (optional s i f) := by
  unfold optional
  split
  · exact hf _
  exact no_row (L := L) r hb s i o

include hb in
theorem safe (a : InsertionIndex) : Safe L r s i o (seven B s i a) := by
  unfold seven
  split
  · apply on_row (L := L) r hb
    intro x
    have low := (cross_width (b := b) (attach s x) r.pos hb).trans
      (ordinary_cap s r.pos hb x)
    exact ⟨B.J_le _,Bill.widen (L := L) ((B.ordinary _).bill
      (related (step_y s i o r.pos x))) low⟩
  · apply on_row (L := L) r hb
    intro x
    exact ⟨B.J_le _,Bill.widen (L := L) ((B.ordinary _).bill
      (related (step_ordinary s i o r.pos x))) (ordinary_cap s r.pos hb x)⟩
  · apply on_row (L := L) r hb
    intro x
    exact ⟨B.Γ_le _,Bill.widen (L := L) ((B.packing _).bill
      (related (step_ordinary s i o r.pos x))) (ordinary_cap s r.pos hb x)⟩
  · apply on_row (L := L) r hb
    intro x
    exact ⟨B.K_le _,Bill.widen (L := L)
      ((B.across (attach s x)).bill (related (step_y s i o r.pos x)) (related (step_ordinary s i o r.pos x)))
      (ordinary_cap s r.pos hb x)⟩
  · exact ⟨B.Γ_le _,Bill.widen (L := L) ((B.packing _).bill
      (related (step_gate s i o r.pos))) (gate_price i).le⟩
  · exact ⟨B.J_le _,Bill.widen (L := L) ((B.ordinary _).bill
      (related (step_gate s i o r.pos))) (gate_price i).le⟩
  cases s with
  | false => exact no_row (L := L) r hb false i o
  | true =>
    exact ⟨B.K_le _,Bill.widen (L := L)
      ((B.across (extendGate i)).bill (related (step_ordinary true i o r.pos i))
        (related (step_gate true i o r.pos))) (gate_price i).le⟩

def slot (s : Bool) (i : Fin (ℓ^2)) (o : Bool) :=
  let e := insertAt r s i o
  B.J e.val.2 ⊔ join B e

lemma exterior_eq (p : Widths.Placement ℓ V) :
    p.layer (insertAt r s i o).val.1 = p.zone (exterior s i) :=
  p.zone_diag (insertAt r s i o).val.1.property.1

include hb in
theorem channel {n : ℕ} (mul : n ≤ 11) :
    ∃ c : ReceiverData G σ (p.layer (insertAt r s i o).val.2).toFinset F
      (p.zone (exterior s i)) (seven B s i) (fun _ => n),
      c.supports = slot B r s i o := by
  have outside : p.zone (exterior s i) ⊆
      (↑(p.layer (insertAt r s i o).val.1).toFinset : Set V) := by
    rw [Set.coe_toFinset,exterior_eq r s i o p]
  exact certified_free (L := L) (i := (insertAt r s i o).val.2)
    (j := (insertAt r s i o).val.1) (w := fun _ => gateWidth ℓ b)
    (Q := seven B s i) (B.ordinary _) (B.across (insertAt r s i o))
    outside (fun a => (safe B r hb s i o a).price)
    (insert_budget r hb s i o (m := fun _ => n) (q := fun _ => gateWidth ℓ b)
      (fun _ => mul) (fun _ => le_rfl))

include L in
lemma scene_cross (j : Request ℓ) : VTHam.Join.Cancel.Cross σ G := by
  intro x y edge
  have c := (L.calibrated j).sides
  have eq := c.opposite x y (z.sm.positive _ _ edge)
  rcases c.sign y with m|m <;> norm_num [eq,m]

include hb in
theorem receivers (sign : ∀ x, σ x = if p.side x then 1 else -1) :
    ∃ a : Receivers p s r.pos i G σ (seven B s i),
      a.first.supports = slot B r s i true ∧
      a.second.supports = slot B r s i false := by
  obtain ⟨one,h₁⟩ := channel B r hb s i true (n := 11) le_rfl
  obtain ⟨two,h₂⟩ := channel B r hb s i false (n := 10) (by decide)
  have many : 2 ≤ ℓ := (by decide : 2 ≤ 1000000).trans r.length
  have allowed := iSup_le (fun a => (safe B r hb s i true a).inside)
  have polar (x : V) : σ x = 1 ↔ p.side x = true := by
    rw [sign]
    cases p.side x <;> norm_num
  let j := (insertAt r s i true).val.2
  let k := (insertAt r s i false).val.2
  exact ⟨⟨many,polar,scene_cross (L := L) j,allowed,(p.layer j).toFinset,
    (p.layer k).toFinset,Set.coe_toFinset _,Set.coe_toFinset _,F,F,one,two⟩,h₁,h₂⟩

end VTHam.Layers.Tables
end
end

section
/-!
The threshold depends on the number of sheets, which is either one
or two. The proof takes the larger of the two thresholds at the end.
-/
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
namespace VTHam.Scale
open Layers Widths Source

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {X S : Finset V} {d M b : ℕ} {μ : ℝ} {c : Fixed}

abbrev Home (c : Fixed) (b : ℕ) (G : SimpleGraph V) (d M : ℕ) (μ : ℝ) :=
  Setting G d M c.t c.q₀ c.D c.ℓ b c.ε μ

structure Threshold (c : Fixed) (b : ℕ) where
  μ : ℝ
  C : ℕ
  d₀ : ℕ
  pos : 0 < C
  large : ∀ d M : ℕ, d₀ ≤ d → 2*c.ε*d+1 ≤ (M:ℝ) → Nonempty (LengthData c b M)
  fits : ∀ d : ℕ, d₀ ≤ d → ∀ h : ℕ, (h:ℝ) ≤ μ^2*d →
    Parameters.Fits c.t c.D (groupSize c.ℓ b) (requests c.ℓ) d h c.ε μ (unitWidth c.ℓ b)
  size : ∀ d n f : ℕ, d₀ ≤ d → C*n ≤ d → f ≤ 2*n →
    ((2*(f+2)*groupSize c.ℓ b : ℕ):ℝ) ≤ μ^2*d

theorem threshold (c : Fixed) (hb : 0 < b) : Nonempty (Threshold c b) := by
  obtain ⟨M₀,lo⟩ := c.length_range hb
  obtain ⟨d₁,large⟩ := large_minimum c.start.ep M₀
  have gp : 0 < groupSize c.ℓ b := blockSize_pos c.positive hb (by decide)
  obtain ⟨μ,mp,go⟩ := c.start.fits gp (requests c.ℓ)
    (unitWidth_pos c.positive hb) (Source.basic c.positive hb)
  obtain ⟨d₂,fits⟩ := eventually_atTop.1 go
  obtain ⟨C,cp,pay⟩ := allowance mp (groupSize c.ℓ b)
  refine ⟨⟨μ,C,d₁+d₂+C,cp,?_,?_,?_⟩⟩
  · intro d M hd hm
    exact lo M (large d M (by omega) hm)
  · intro d hd
    exact fits d (by omega)
  · intro d n f hd hn hf
    exact small_exclusion pay (by omega) hn hf

namespace Threshold
variable (r : Threshold c b)

lemma enter (hc : G.Connected) (vt : ∀ x y : V, ∃ f : G ≃g G, f x = y)
    (regular : Regular G d) (hd : r.d₀ ≤ d) :
    ∃ M, Nonempty (Home c b G d M r.μ) ∧ Nonempty (LengthData c b M) := by
  let _ := hc.nonempty
  obtain ⟨M,low⟩ := Dense.minimum regular c.start.cap
  exact ⟨M,world c.start (r.fits d hd) hc vt regular low,r.large d M hd low.size⟩

end Threshold
#print axioms threshold
end VTHam.Scale
end
end

section
/-!
# Finishing on the sampled layers

The retained data give the census before any reserve vertices are
released. Only the final support identity changes when these vertices
are put back. The tables supplied to joinTables are the actual weaves.
-/

noncomputable section

namespace VTHam.Join.Coordinates

open Set SimpleGraph Columns Columns.Tracks Exits Widths Source
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
    {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ}
    {z : Layers.World G d M t q₀ D N C ε μ u} {T : Scene z ℓ b}
    {X S : Finset V} {P K H J : SimpleGraph V} {R : Samples T.laid}
    {B : R.Run true} (E : R.Doors B J) (A : R.Run false)

lemma positioned {s : Bool} (r : R.Run s) : Placed T.g s r.attached :=
  ⟨fun _ => rfl,fun _ => rfl⟩

lemma positionedGates : Gates T.g E.packed := fun _ => rfl

abbrev firstZone :=
  territory T.g false A.packed E.attached.aPoints ∅

abbrev secondZone (I : Set V) :=
  territory T.g true B.packed (E.packed.area \ E.attached.aPoints) I

lemma avoidsReserve : Disjoint (firstZone E A) (T.g.zone (reserve ℓ)) :=
  (offFirst (positioned A) (positionedGates E) (E.attached.a_sub.trans E.packed.included)).mono_right
    (fun _ h => Or.inr h)

variable [DecidableEq V] (r : Retain T X S P)
    {I L : Type} {cap k cap' : ℕ}
    (w : Front.First E.attached A.packed (E.apart A) I G K (firstZone E A) cap k)
    {R₀ H₀ : SimpleGraph V} {tree : Fifteen G (switchPair T.g) (allCores T.g) t}
    (o : Front.Opened (Samples.circuit E A w) H₀ R₀ tree)

section
omit [DecidableEq V]

lemma inactive (x : V) (hx : T.g.live x) : x ∉ r.W := fun h => T.active _ hx (r.frozen h)

include r in
lemma immobile : (↑S : Set V) ⊆ margin T.g :=
  fun _ h => inactive_margin (inactive r) (r.prescribed h)

lemma disjointRest : Disjoint o.rest (↑r.W : Set V) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hw
  have hr : x ∈ T.g.zone (reserve ℓ) := by rw [reserves]; exact hx.1
  exact inactive r x hr.1 hw

lemma returned : o.rest ∪ (↑r.W : Set V) ⊆ margin T.g :=
  Set.union_subset (Set.inter_subset_left.trans (released T.g)) (inactive_margin (inactive r))

end

lemma count_all : Front.Census (Samples.circuit E A w) (secondZone E ↑r.W)
    (switchPair T.g ∪ allCores T.g) X S :=
  census (positioned A) (positioned B) (positionedGates E) (E.attached.a_sub.trans E.packed.included)
    (inactive r) r.prescribed r.all (Front.first_cover E.attached A.packed (E.apart A) w)

open Cancel

/-- The three inputs of secondTable following SecondData. The charge
is exactly the output of Samples.open_paid for this opening. -/
theorem startB (h : Sized (Layers.Parameters.beta t D ε) ℓ) (hb : 0 < b)
    (pay : Paid (signed (Layers.Tiling.polarity T.A) (fun v => 2 * mass o.rest v))
      (returnSupport h.pos R.J R.Γ) (fun _ => 4)) :
    (↑S : Set V) ⊆ margin T.g ∧
    o.rest ∪ (↑r.W : Set V) ⊆ margin T.g ∧
    Ready (rank T.g true) (2 * count ℓ) ⊥ P (guarded G P (↑S : Set V)) ⊤
      (first T.g true ∪ (o.rest ∪ ↑r.W)) (first T.g true) ∅ := by
  refine ⟨immobile r,returned E A r w o,?_⟩
  have free : o.rest ⊆ T.g.zone (reserve ℓ) := by
    rw [reserves]
    exact Set.inter_subset_left
  have cap := high T.g true ((by decide : 2 ≤ 1000000).trans h.length)
  rw [first_eq] at cap ⊢
  exact Layers.Tables.close R h hb r (fun _ => le_rfl) free pay cap

/-- Last step. Supply K and w from firstTable, the opening o from
Samples.open_paid and H and v from secondTable. The four inequalities
are precisely the subgraph certificates accompanying those weaves. -/
def finish (v : Front.Second B.packed L G H (secondZone E (o.rest ∪ ↑r.W)) cap' k)
    (h : 0 < ℓ) (room : 2*(gateSize M)^2+2 < k)
    (trueA : K ≤ G) (extensions : E.attached.extensions ≤ H) (trueB : H ≤ G ⊔ P)
    (exactOn : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y ↔ P.Adj x y)
    (straight : v.H.support = area T.g true) :
    Join.Witness G X S P := by
  have sub : (↑S : Set V) ⊆ ↑T.F := fun _ hx => r.frozen (r.prescribed hx)
  have away : Disjoint v.H.support (↑S : Set V) := by
    rw [straight]
    exact (straight_clear T.g true h).mono_right (immobile r)
  exact Front.joinTables E.attached A.packed (E.apart A) w v o
    (count_all E A r w) release_eq extensions le_rfl room
    A.inc B.inc E.inc (B.clear.mono_right sub) (E.clear.mono_right sub)
    trueA trueB away exactOn

end VTHam.Join.Coordinates
end
end

section
/-!
# The graph for the early insertions

For each direction, the live receiving and exterior sets of distinct
indices are disjoint. Trimming frozen vertices is essential here.
-/
set_option maxHeartbeats 800000
noncomputable section
open Finset SimpleGraph
open scoped Classical
open VTHam.Widths VTHam.Join.Cancel

namespace VTHam.Layers.Tables

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ} {F : Finset V} {σ : V → ℝ}
  {z : World G d M t q₀ D N C ε μ u} {p : Widths.Placement ℓ V}
  {L : LaidOut z σ F p b} (B : Samples L)
  (r : Sized (Parameters.beta t D ε) ℓ) (hb : 0 < b)


open VTHam.Join.Coordinates

lemma add_bound {H K : SimpleGraph V} {a b : ℕ} {x : V}
    (ha : (H.neighborSet x).ncard ≤ a) (hb : (K.neighborSet x).ncard ≤ b) :
    ((H ⊔ K).neighborSet x).ncard ≤ a + b :=
  (Set.ncard_union_le (H.neighborSet x) (K.neighborSet x)).trans (Nat.add_le_add ha hb)

lemma separate_bound {I : Type} {d : ℕ} (H : I → SimpleGraph V)
    (dis : ∀ ⦃i j x y z⦄, (H i).Adj x y → (H j).Adj x z → i = j)
    (cap : ∀ i x, ((H i).neighborSet x).ncard ≤ d) (x) :
    ((⨆ i, H i).neighborSet x).ncard ≤ d := by
  by_cases used : ∃ i y, (H i).Adj x y
  · obtain ⟨i,y,edge⟩ := used
    refine (Set.ncard_le_ncard ?_).trans (cap i x)
    intro z h
    obtain ⟨j,k⟩ := iSup_adj.mp h
    obtain rfl := dis edge k
    exact k
  have empty : (⨆ i, H i).neighborSet x = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    intro y e
    obtain ⟨i,k⟩ := iSup_adj.mp e
    exact used ⟨i,y,k⟩
  rw [empty,Set.ncard_empty]
  exact Nat.zero_le _

variable {s o : Bool} {i j : Fin (ℓ^2)}

lemma slot_loc {x y : V} (edge : (slot B r s i o).Adj x y) :
    p.slot x ∈ exterior s i ∨
    p.slot x ∈ (step r.pos s (insertion r.pos i,o)).slots (p.side x) := by
  let k := insertAt r s i o
  have ext (h : x ∈ (p.layer k.val.1).toFinset) : p.slot x ∈ exterior s i := by
    rw [Set.mem_toFinset,exterior_eq] at h
    exact h.2
  rcases edge with e|e
  · exact Or.inr (Set.mem_toFinset.mp ((B.cuts k.val.2).inside _ _ e)).2
  rcases (B.across k).left e with a|a
  · exact Or.inl (ext a.1)
  exact Or.inr (Set.mem_toFinset.mp a.2).2

lemma slot_unique {x y w : V} (a : (slot B r s i o).Adj x y)
    (c : (slot B r s j o).Adj x w) : i = j := by
  rcases slot_loc B r a with ai|ai <;> rcases slot_loc B r c with cj|cj
  · exact Classical.byContradiction fun ne =>
      disjoint_left.mp (exterior_disjoint s ne) ai cj
  · exact False.elim (disjoint_left.mp (exterior_apart _ _ _ _ _) ai cj)
  · exact False.elim (disjoint_left.mp (exterior_apart _ _ _ _ _) cj ai)
  have eq : insertion r.pos i = insertion r.pos j := congrArg Prod.fst
    (step_unique r.pos s (p.side x) (k := (insertion r.pos i,o))
      (k' := (insertion r.pos j,o)) rfl ai cj)
  apply Fin.ext
  have E := congrArg (fun v : Fin (steps ℓ) => v.succ.val) eq
  rw [insertion_right, insertion_right] at E
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left r.pos E)

lemma slot_degree (s o : Bool) (i : Fin (ℓ^2)) (x : V) :
    ((slot B r s i o).neighborSet x).ncard ≤ 4*t := by
  let k := insertAt r s i o
  have ab : ((join B k).neighborSet x).ncard ≤ 2*t :=
    (Set.ncard_le_ncard (show (join B k).neighborSet x ⊆ (B.K k).neighborSet x
      from fun _ e => e.1)).trans ((B.across k).degree x)
  rw [show 4*t = 2*t+2*t by omega]
  exact add_bound ((B.ordinary k.val.2).degree x) ab

def slots (s : Bool) :=
  (⨆ i, slot B r s i true) ⊔ (⨆ i, slot B r s i false)

lemma slots_degree (s : Bool) (x : V) : ((slots B r s).neighborSet x).ncard ≤ 8*t := by
  have k (o : Bool) : ((⨆ i, slot B r s i o).neighborSet x).ncard ≤ 4*t :=
    separate_bound _ (fun _ _ _ _ _ a c => slot_unique B r a c) (slot_degree B r s o) x
  rw [show 8*t = 4*t + 4*t by omega]
  exact add_bound (k true) (k false)

lemma slots_le (s : Bool) : slots B r s ≤ G := by
  have k (o : Bool) : (⨆ i, slot B r s i o) ≤ G :=
    iSup_le fun _ => sup_le (B.J_le _) (join_le B _)
  exact sup_le (k true) (k false)

include hb in
theorem cover (s : Bool) (sign : ∀ x, σ x = if p.side x then 1 else -1) :
    ∃ a : ∀ i, Receivers p s r.pos i G σ (seven B s i),
      ∀ i, (a i).first.supports ⊔ (a i).second.supports ≤ slots B r s := by
  choose a ha using fun i => receivers B r hb s i sign
  refine ⟨a,fun i => ?_⟩
  rw [(ha i).1,(ha i).2]
  exact sup_le_sup (le_iSup (fun j => slot B r s j true) i)
    (le_iSup (fun j => slot B r s j false) i)

end VTHam.Layers.Tables
end
end

section
/-!
# Actual incidence and matching certificates for the insertion stages

Use the reference edges of the very same sampled layers and the
corresponding packing and crossing graphs.
-/
set_option maxHeartbeats 800000
noncomputable section
open Finset SimpleGraph
open scoped Classical
open VTHam.Widths VTHam.Join.Cancel

namespace VTHam.Layers.Tables

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ} {F : Finset V} {σ : V → ℝ}
  {z : World G d M t q₀ D N C ε μ u} {p : Widths.Placement ℓ V}
  {L : LaidOut z σ F p b} (B : Samples L)
  (r : Sized (Parameters.beta t D ε) ℓ) (hb : 0 < b)


open VTHam.Join.Coordinates VTHam.Exits
variable {s : Bool} {i : Fin (ℓ^2)} {n : ℕ}
  {J : SimpleGraph V} (R : References p B.J)

lemma optional_at (f : Fin (rows ℓ s) → SimpleGraph V)
    (x : Fin (rows ℓ s)) (eq : x.val = i.val) :
    optional s i f = f x := by
  have k : i.val < rows ℓ s := eq ▸ x.isLt
  rw [optional,dif_pos k]
  exact congrArg f (Fin.ext eq.symm)

lemma under_seven {x : Fin (rows ℓ s)} (eq : x.val = i.val)
    (f : Fin (rows ℓ s) → SimpleGraph V) (a : InsertionIndex)
    (atA : seven B s i a = optional s i f) :
    f x ≤ ⨆ j, seven B s i j := by
  rw [← optional_at f x eq,← atA]
  exact le_iSup _ _

def ordinary_bill {x : Fin (rows ℓ s)} (eq : x.val = i.val)
    {P : CyclePacking (B.Γ (attach s x).val.2) J (p.zone (ordinary (row s x))) n}
    (a : Exits.Ordinary G (B.K (attach s x)) (p.zone (last s x)) P) :
    OrdinaryBill a (seven B s i) where
  Y := R.matchGraph (attach s x).val.1
  O := R.matchGraph (attach s x).val.2
  last := by
    rw [R.degree]
    exact congrArg mass (p.zone_diag (attach s x).val.1.property.1)
  ref := by
    rw [R.degree]
    exact congrArg mass (p.zone_diag (attach s x).val.2.property.1)
  y := (R.sub _).trans (under_seven B eq (fun j => B.J (attach s j).val.1) 0 rfl)
  z := (R.sub _).trans (under_seven B eq (fun j => B.J (attach s j).val.2) 1 rfl)
  contact := under_seven B eq (fun j => B.K (attach s j)) 3 rfl
  packed := under_seven B eq (fun j => B.Γ (attach s j).val.2) 2 rfl

lemma gate_packed (s : Bool) (i : Fin (ℓ^2)) :
    B.Γ (extendGate i).val.2 ≤ ⨆ j, seven B s i j :=
  le_iSup (seven B s i) (4 : InsertionIndex)

def gate_bill {X : Set V}
    {P : CyclePacking (B.Γ (extendGate i).val.2) J (p.zone (gate i)) n}
    (a : Exits.Gate G (B.K (extendGate i)) X P) : GateBill a (seven B true i) where
  H := R.matchGraph (extendGate i).val.2
  ref := by
    rw [R.degree]
    exact congrArg mass (p.zone_diag (extendGate i).val.2.property.1)
  e := (R.sub _).trans (le_iSup (seven B true i) (5 : InsertionIndex))
  contact := le_iSup (seven B true i) (6 : InsertionIndex)
  packed := gate_packed B true i

lemma zone_eq (x : Fin (rows ℓ s)) (eq : x.val = i.val) :
    p.zone (exterior s i) = p.zone (gate i) ∪ p.zone (ordinary (row s x)) := by
  have h : i.val < rows ℓ s := eq ▸ x.isLt
  rw [exterior,p.zone_union,rowAt,dif_pos h,show (⟨i.val,h⟩ : Fin (rows ℓ s)) = x from Fin.ext eq.symm]

lemma outside (x : Fin (rows ℓ s)) (eq : x.val = i.val) :
    p.zone (ordinary (row s x)) ∪ p.zone (gate i) ⊆ p.zone (exterior s i) := by
  rw [zone_eq x eq, Set.union_comm]

lemma disjoint_gate (x : Fin (rows ℓ s)) (i : Fin (ℓ^2)) :
    Disjoint (p.zone (ordinary (row s x))) (p.zone (gate i)) :=
  p.separate (Block.disjoint (by intro h; cases h))

lemma gate_subset (s : Bool) (i : Fin (ℓ^2)) :
    p.zone (gate i) ⊆ p.zone (exterior s i) := by
  rw [exterior,p.zone_union]
  exact Set.subset_union_left

end VTHam.Layers.Tables
end
end

section
/-!
Reduce to a single bipartite construction with an already selected
placement. No constant depends on the original vertex type.
-/
noncomputable section
open SimpleGraph Finset Filter
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers
namespace VTHam.Scale
open Layers Widths Source

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {X S : Finset V} {d M b : ℕ} {μ : ℝ} {c : Fixed}

open Target

def Construction (c : Fixed) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {b d M : ℕ} {μ : ℝ} (z : Home c b G d M μ) (T : Scene z c.ℓ b)
    {X S : Finset V} {H : SimpleGraph V}, 0 < b → LengthData c b M →
    Retain T X S H → Nonempty (Join.Witness G X S H)

set_option maxHeartbeats 1600000 in
theorem both_branches (build : Construction c) (r : Threshold c 1) (s : Threshold c 2)
    (hc : G.Connected) (vt : ∀ x y : V, ∃ f : G ≃g G, f x = y)
    (reg : ∀ x, G.degree x = d) (hd : max r.d₀ s.d₀ ≤ d)
    (dis : Disjoint X S) (budget : max r.C s.C * (X.card + S.card) ≤ d)
    (hm : Target.Matching S H) (bal : Balanced G X H) (mark : Target.Marked G X H) :
    Join.Built G X S H := by
  have rg : Regular G d := fun x => (SimpleGraph.ncard_neighborSet G x).trans (reg x)
  have sum := Finset.card_union_le X S
  by_cases bip : G.IsBipartite
  · obtain ⟨M,⟨z⟩,⟨l⟩⟩ := r.enter hc vt rg ((max_le_iff.mp hd).1)
    obtain ⟨a,ha⟩ := bipartite_iff_properSides.mp bip
    have bn := (Nat.mul_le_mul_right _ (le_max_left r.C s.C)).trans budget
    obtain ⟨T,⟨w⟩⟩ := direct z c.positive a ha dis hm bal
      (r.size _ _ _ (max_le_iff.mp hd).1 bn (by omega))
    exact .direct (build V G z T (by decide) l w).some
  · have rr : Regular G.bipartiteDoubleCover d := fun x =>
      (SimpleGraph.ncard_neighborSet _ x).trans (Target.regular_double reg x)
    obtain ⟨M,⟨z⟩,⟨l⟩⟩ := s.enter (connected_double hc bip) (transitive_double vt)
      rr (max_le_iff.mp hd).2
    have bn := (Nat.mul_le_mul_right _ (le_max_right r.C s.C)).trans budget
    have card := (copies_card (X ∪ S)).trans (Nat.mul_le_mul_left 2 sum)
    obtain ⟨T,a,⟨w⟩⟩ := double z c.positive dis hm bip mark
      (s.size _ _ _ (max_le_iff.mp hd).2 bn card)
    exact .double a (build _ _ z T (by decide) l w).some

theorem close (build : Construction c) : Target.TheoremB := by
  obtain ⟨r⟩ := threshold c (by decide : 0 < 1)
  obtain ⟨s⟩ := threshold c (by decide : 0 < 2)
  refine Join.theoremB_of_tables (max r.C s.C) (max r.d₀ s.d₀)
    (r.pos.trans_le (le_max_left _ _)) ?_
  intro V _ _ G d hc vt reg hd X S H dis budget hm bal mark
  exact both_branches build r s hc vt reg hd dis budget hm bal mark

#print axioms close
end VTHam.Scale
end
end

section
/-!
First choose the ordinary rows. Next reserve the straight columns
and use them, together with the early attachments, to choose the
gate cycles. Only the assignment to the turns is still free.
-/
noncomputable section
open SimpleGraph
open scoped Classical

namespace VTHam.Scale
open Widths Source Columns

variable {V : Type} [Fintype V] [DecidableEq V] {G P : SimpleGraph V}
    {X S : Finset V} {d M b : ℕ} {μ : ℝ} {c : Fixed}
    {z : Home c b G d M μ} {T : Scene z c.ℓ b}

lemma large (c : Fixed) : 2 ≤ c.ℓ := (by decide : 2 ≤ 1000000).trans c.size.length

lemma ample (l : LengthData c b M) : Space z l.m l.l bound :=
  ⟨l.room,l.small⟩

lemma ordinary_rows (s : Samples T.laid) (i : Bool) : Nonempty (s.Run i) := by
  have h := c.degree
  exact s.run_at i (fun _ _ e => T.cross e) c.height c.fit (by omega)

theorem positions (s : Samples T.laid) (A : s.Run false) (B : s.Run true)
    (l : LengthData c b M) (H : SimpleGraph V)
    (edges : ∀ x, (H.neighborSet x).ncard ≤ 8*c.t+4) :
    ∃ J : SimpleGraph V, H ≤ J ∧
      (∀ i, s.Γ (extendGate i).val.2 ≤ J) ∧
      (∀ i, (A.packed.cycles i).graph ≤ J) ∧
      Loom T.g false G J l.a l.k l.l bound ∧ Nonempty (s.Doors B J) := by
  obtain ⟨Q,_,deg,make⟩ := T.ready (a := l.a) (k := l.k) c.positive false (ample l)
  let J := metric s Q H
  have cap := metric_bound s deg edges c.degree
  exact ⟨J,le_sup_right.trans le_sup_left,gate_sub s Q H,ordinary_sub s Q H A,
    make J (le_sup_left.trans le_sup_left),
    s.doors_at B J (fun _ _ e => T.cross e) c.height c.fit cap⟩

#print axioms positions
end VTHam.Scale
end
end

section
/-!
# Fixed support for the first table

Only the compressed last attachments and the three end matchings
supplement the insertion supports. The bound is independent of the
number of rows. No gate paths or gate cycles have been chosen yet.
-/
set_option maxHeartbeats 1000000
noncomputable section
open Finset SimpleGraph
open scoped Classical
open VTHam.Widths VTHam.Join.Cancel

namespace VTHam.Layers.Tables

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ} {F : Finset V} {σ : V → ℝ}
  {z : World G d M t q₀ D N C ε μ u} {p : Widths.Placement ℓ V}
  {L : LaidOut z σ F p b} (B : Samples L)
  (r : Sized (Parameters.beta t D ε) ℓ) (hb : 0 < b)


open VTHam.Join.Coordinates VTHam.Columns VTHam.Columns.Tracks
variable {s : Bool} {J : SimpleGraph V} (R : References p B.J)


lemma placed (A : B.Run s) : Placed p s A.attached :=
  ⟨fun _ => rfl,fun _ => rfl⟩

lemma gates {D₁ : B.Run true} (E : B.Doors D₁ J) : Gates p E.packed :=
  fun _ => rfl

def initial (h : 0 < ℓ) : Request ℓ :=
  Request.diag (U := column false 0) (by rw [card_column]; exact h.trans_le (rows_bounds h false).1)

def terminalAt (h : 0 < ℓ) (s o : Bool) :=
  step h s (lastIndex h,o)

def terminals (h : 0 < ℓ) (s : Bool) :=
  R.matchGraph (terminalAt h s true) ⊔ R.matchGraph (terminalAt h s false)

def attachments (A : B.Run false) :=
  (R.matchGraph (initial r.pos) ⊔ terminals B R r.pos false) ⊔ Rows.lastChords A.attached

def early (A : B.Run false) :=
  slots B r false ⊔ attachments B r R A

lemma single {H : SimpleGraph V} {Y : Set V} (eq : valency H = mass Y) (x : V) :
    (H.neighborSet x).ncard ≤ 1 := by
  have h := congrFun eq x
  rw [valency,mass] at h
  split at h <;> omega

lemma last_degree (A : B.Run s) (x : V) :
    ((Rows.lastChords A.attached).neighborSet x).ncard ≤ 1 := by
  have a := placed B A
  have h : Harness (Rows.lastPaths A.attached) (Rows.lastChords A.attached)
      (Rows.lastUsed A.attached) (⋃ i, A.attached.last i) (Rows.tips A.attached) :=
    Harness.family (fun i => Rows.physical (A.attached.row i).path)
      (Rows.separate _ a.disjoint (by rw [a.last]; exact a.col _))
  exact single h.degree x

lemma end_degree (A : B.Run false) (x : V) :
    ((attachments B r R A).neighborSet x).ncard ≤ 4 :=
  add_bound (add_bound (single (R.degree _) x)
    (add_bound (single (R.degree _) x) (single (R.degree _) x))) (last_degree B A x)

lemma early_degree (A : B.Run false) (x : V) :
    ((early B r R A).neighborSet x).ncard ≤ 8*t + 4 :=
  add_bound (slots_degree B r false x) (end_degree B r R A x)

lemma terminal_bill (sign : ∀ x, σ x = if p.side x then 1 else -1)
    (inc : terminals B R r.pos s ≤ J) : FinalData p s r.pos G J σ := by
  refine ⟨?_,scene_cross (L := L) (initial r.pos),?_⟩
  · intro x
    rw [sign]
    cases p.side x <;> norm_num
  intro o
  refine ⟨R.matchGraph (terminalAt r.pos s o),
    le_inf ((R.sub _).trans (B.J_le _)) (le_trans ?_ inc),R.degree _⟩
  cases o
  · exact le_sup_right
  exact le_sup_left

lemma initial_bill (inc : R.matchGraph (initial r.pos) ≤ J) :
    ∃ H, H ≤ G ⊓ J ∧ valency H = mass (first p false) := by
  refine ⟨_,le_inf ((R.sub (initial r.pos)).trans (B.J_le _)) inc,?_⟩
  rw [R.degree,first_eq,initial,p.zone_diag]

end VTHam.Layers.Tables
end
end

section
/-!
# Passing the actual support samples to the two fixed tables

The A graph is fixed before choosing the gate packing. The B table
accepts any unused reserve with the stated return bill, with the
prescriptions protected by the initial scene.
-/
set_option maxHeartbeats 1000000
noncomputable section
open Finset SimpleGraph
open scoped Classical
open VTHam.Widths VTHam.Join.Cancel

namespace VTHam.Layers.Tables

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {d M t q₀ D N C ℓ b : ℕ} {ε μ u : ℝ} {F : Finset V} {σ : V → ℝ}
  {z : World G d M t q₀ D N C ε μ u} {p : Widths.Placement ℓ V}
  {L : LaidOut z σ F p b} (B : Samples L)
  (r : Sized (Parameters.beta t D ε) ℓ) (hb : 0 < b)


open VTHam.Join.Coordinates VTHam.Columns VTHam.Columns.Tracks
variable {s : Bool} {J : SimpleGraph V} (R : References p B.J)


include hb in
theorem first_data (sign : ∀ x, σ x = if p.side x then 1 else -1)
    (A : B.Run false) {O : B.Run true} (E : B.Doors O J)
    (inc : early B r R A ≤ J) :
    Nonempty (FirstData p r.pos σ (seven B false) A.attached E.packed J) := by
  obtain ⟨a,h⟩ := cover B r hb false sign
  have inSlots : slots B r false ≤ J := le_sup_left.trans inc
  have ends : attachments B r R A ≤ J := le_sup_right.trans inc
  have last : R.matchGraph (initial r.pos) ⊔ terminals B R r.pos false ≤ J :=
    le_sup_left.trans ends
  refine ⟨a,?_,gate_packed B false,fun i => (h i).trans inSlots,
    terminal_bill B r R sign (le_sup_right.trans last),le_sup_right.trans ends,
    initial_bill B r R (le_sup_left.trans last)⟩
  intro i hi
  exact ordinary_bill B R (s := false) (i := i) (x := ⟨i.val,hi⟩) rfl (A.paths ⟨i.val,hi⟩)

include hb in
theorem fixedA (sign : ∀ x, σ x = if p.side x then 1 else -1)
    (A : B.Run false) {O : B.Run true} (E : B.Doors O J)
    (inc : early B r R A ≤ J) :
    Ready (rank p false) (2*VTHam.Join.Coordinates.count ℓ) E.attached.aPairs ⊥ G J
      (footprint p false A.packed E.attached.aPoints ∅) (boundary p false)
      (A.packed.covered ∪ E.attached.aPoints) := by
  obtain ⟨data⟩ := first_data B r hb R sign A E inc
  exact firstFixed ((by decide : 2 ≤ 1000000).trans r.length)
    (placed B A) (gates B E) E.attached data

include hb R in
theorem second_data (sign : ∀ x, σ x = if p.side x then 1 else -1)
    {O : B.Run true} (E : B.Doors O J) :
    Nonempty (SecondData p r.pos σ (seven B true) E.attached) := by
  obtain ⟨a,_⟩ := cover B r hb true sign
  refine ⟨a,?_,?_,terminal_bill B r R sign le_top⟩
  · intro i
    exact ordinary_bill B R (s := true) (i := i) (x := i) rfl (O.paths i)
  intro i
  exact gate_bill B R (i := i) (E.paths i)

open VTHam.Source

section Scene

variable [DecidableEq V] {T : Scene z ℓ b} {X S : Finset V} {Q : SimpleGraph V}

lemma retained_margin (P : Retain T X S Q) :
    (↑P.W : Set V) ⊆ margin T.g := by
  intro x hx
  exact Or.inl (fun live => T.active x live (P.frozen hx))

theorem fixedB (D₁ : Samples T.laid) (h : Sized (Parameters.beta t D ε) ℓ) (pos : 0 < b)
    (refs : References T.g D₁.J) {O : D₁.Run true} (E : D₁.Doors O J) (P : Retain T X S Q)
    {m : ReturnIndex ℓ → ℕ} (mul : ∀ j, m j ≤ 4)
    {I : Set V} (free : I ⊆ T.g.zone (reserve ℓ))
    (pay : Paid (signed (Tiling.polarity T.A) (fun v => 2 * mass I v))
      (returnSupport h.pos D₁.J D₁.Γ) m) :
    Ready (rank T.g true) (2*VTHam.Join.Coordinates.count ℓ) ⊥ (Q ⊔ E.attached.extensions)
      (guarded G Q (↑S : Set V)) ⊤
      (footprint T.g true O.packed (E.packed.area \ E.attached.aPoints) (I ∪ ↑P.W))
      (boundary T.g true) O.packed.covered := by
  have many := (by decide : 2 ≤ 1000000).trans h.length
  have cap := high T.g true many
  rw [first_eq] at cap
  have origin := close D₁ h pos P mul free pay cap
  rw [← first_eq T.g true] at origin
  have away := (Finset.coe_subset.mpr P.prescribed).trans (retained_margin P)
  have out : I ∪ ↑P.W ⊆ margin T.g :=
    Set.union_subset (fun _ e => Or.inr (free e)) (retained_margin P)
  obtain ⟨a⟩ := second_data D₁ h pos refs T.sign E
  exact secondFixed many (placed D₁ O) (gates D₁ E) E.attached a away out origin

end Scene

end VTHam.Layers.Tables
end
end

section
/-!
The first table. Its prescribed gate pairs are chosen after the
auxiliary graph, but all possible chords of these pairs already
belong to that graph.
-/
noncomputable section
open SimpleGraph
open scoped Classical

namespace VTHam.Scale
open Widths Source Columns

variable {V : Type} [Fintype V] [DecidableEq V] {G P : SimpleGraph V}
    {X S : Finset V} {d M b : ℕ} {μ : ℝ} {c : Fixed}
    {z : Home c b G d M μ} {T : Scene z c.ℓ b}

open Join.Coordinates
open Layers.Tables

variable (s : Samples T.laid) (A : s.Run false) {B : s.Run true}
    {J : SimpleGraph V} (E : s.Doors B J) (R : References T.g s.J)

set_option maxHeartbeats 1200000 in
theorem lay_first (hb : 0 < b) (l : LengthData c b M)
    (chords : early s c.size R A ≤ J)
    (gate : ∀ i, s.Γ (extendGate i).val.2 ≤ J)
    (ord : ∀ i, (A.packed.cycles i).graph ≤ J)
    (lo : Loom T.g false G J l.a l.k l.l bound) :
    ∃ K ≤ G, Nonempty (Front.First E.attached A.packed (E.apart A) (port T.g false)
      G K (firstZone E A) c.cap l.k) := by
  obtain ⟨data⟩ := first_data s c.size hb R T.sign A E chords
  have many := (by decide : 2 ≤ 1000000).trans c.size.length
  obtain ⟨K,sub,w,_⟩ := firstTable many (placed s A) (VTHam.Layers.Tables.gates s E) E.attached data
    (fun _ => rfl) gate ord lo (by decide) l.columns l.lengths.names
  exact ⟨K,sub,⟨w⟩⟩

#print axioms lay_first
end VTHam.Scale
end
end

section
/-!
Open the actual first table and fix the exact set to be released.
The second table absorbs this set and the retained vertices before
the two circuits are joined.
-/
noncomputable section
open SimpleGraph
open scoped Classical

namespace VTHam.Scale
open Widths Source Columns

variable {V : Type} [Fintype V] [DecidableEq V] {G P : SimpleGraph V}
    {X S : Finset V} {d M b : ℕ} {μ : ℝ} {c : Fixed}
    {z : Home c b G d M μ} {T : Scene z c.ℓ b}

open Join.Coordinates Layers.Tables

variable (s : Samples T.laid) (A : s.Run false) {B : s.Run true}
    {J K : SimpleGraph V} (E : s.Doors B J) (R : References T.g s.J)

set_option maxHeartbeats 1600000 in
include R in
theorem after_first (hb : 0 < b) (l : LengthData c b M) (r : Retain T X S P)
    (sub : K ≤ G)
    (w : Front.First E.attached A.packed (E.apart A) (port T.g false)
      G K (firstZone E A) c.cap l.k) :
    Nonempty (Join.Witness G X S P) := by
  obtain ⟨tree,o,pay⟩ := Samples.open_paid E A w c.positive R c.packets
    c.packing c.enough l.enough l.lengths (fun _ _ e => T.cross e)
    T.cross_sign (avoidsReserve E A)
  obtain ⟨away,out,start⟩ := startB E A r w o c.size hb pay
  obtain ⟨data⟩ := second_data s c.size hb R T.sign E
  have many := (by decide : 2 ≤ 1000000).trans c.size.length
  have late := T.late (a := l.a) (k := l.k) c.positive
    (show Space z l.m l.l bound from ⟨l.room,l.small⟩)
  obtain ⟨H,ext,sub',fixed,v,straight⟩ :=
    secondTable many (placed s B) (VTHam.Layers.Tables.gates s E) E.attached data away out start
      late (by decide) l.columns l.lengths.names
  exact ⟨finish E A r w o v c.positive l.lengths.conflicts sub ext sub' fixed straight⟩

#print axioms after_first
end VTHam.Scale
end
end

section
/-!
The order of choices in the construction. Both tables, and all
matchings used to transfer payments, use the same sample s.
-/
noncomputable section
open SimpleGraph
open scoped Classical

namespace VTHam.Scale
open Widths Source Layers.Tables

set_option maxHeartbeats 1200000 in
theorem build (c : Fixed) : Construction c := by
  intro V _ _ G b d M μ z T X S P hb l r
  obtain ⟨s,⟨R⟩⟩ := T.obtainSamples c.positive hb
  obtain ⟨A⟩ := ordinary_rows s false
  obtain ⟨B⟩ := ordinary_rows s true
  obtain ⟨J,chords,gate,ord,lo,⟨E⟩⟩ :=
    positions s A B l (early s c.size R A) (early_degree s c.size R A)
  obtain ⟨K,sub,⟨w⟩⟩ := lay_first s A E R hb l chords gate ord lo
  exact after_first s A E R hb l r sub w

theorem main : Target.TheoremB := by
  obtain ⟨c⟩ := exists_fixed
  exact close (build c)

#print axioms main
end VTHam.Scale
end
end

