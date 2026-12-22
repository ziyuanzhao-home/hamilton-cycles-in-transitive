import VTHam.Front.Rows

/-!
The support and allowed edges of the two tables. The induced condition
on the frozen ends concerns the fixed return paths alone.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Front
open Columns Exits GateRows

variable {V I R L N : Type} [Fintype V] [DecidableEq V]
    {M k q c₁ c₂ : ℕ} {G K T : SimpleGraph V} {S : Finset V}
    {P Q : PackRows V I M} {O : OrdinaryRows G P} {Y Z : Set V}
    (F : GateRows O Q) (A : PackRows V R M) (h : Disjoint A.area Q.area)

variable (a : First F A h L G K Y c₁ k) (b : Second P N G T Z c₂ k)

lemma eligible {side : V → Bool} (inc : ∀ i, A.Γ i ≤ G)
    (flip : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y) :
    Eligible (firstCircuit F A h a) A.area side := by
  constructor
  · intro x hx
    have e := F.ordinary_edge A h a.w x hx
    have u := (A.movable.graph_matching _).inside e
    rw [A.endpoints] at u
    exact A.included u
  · intro x hx
    exact flip ((A.selected_sub inc _) (F.ordinary_edge A h a.w x hx))

lemma nonempty (ne : A.covered.Nonempty) : Nonempty (firstCircuit F A h a).X := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,_⟩ := (show x ∈ Set.range (Subtype.val : (F.first A h).X → V) from
    (F.first_endpoints A h).symm ▸ (show x ∈ A.covered ∪ F.aPoints from .inl hx))
  exact ⟨i⟩

lemma true_first (sub : K ≤ G) (inc : ∀ i, A.Γ i ≤ G) (gates : ∀ i, Q.Γ i ≤ G) :
    (firstCircuit F A h a).graph ≤ G :=
  a.subgraph _ le_rfl sub (F.first_sub A h inc gates _)

lemma true_second {M₀ : SimpleGraph V} (sub : T ≤ G ⊔ M₀) (inc : ∀ i, P.Γ i ≤ G) :
    (secondCircuit b).graph ≤ G ⊔ M₀ :=
  b.subgraph _ le_sup_left sub ((P.selected_sub inc _).trans le_sup_left)

lemma induced_second {M₀ : SimpleGraph V}
    (fixed : ∀ x ∈ S, ∀ y ∈ S, T.Adj x y ↔ M₀.Adj x y)
    (away : Disjoint b.H.support (↑S : Set V)) (off : Disjoint P.area (↑S : Set V)) :
    ∀ x ∈ S, ∀ y ∈ S, (secondCircuit b).graph.Adj x y ↔ M₀.Adj x y := by
  intro x hx y hy
  constructor
  · change (b.H.Adj x y ∨ T.Adj x y) ∨ (P.movable.graph b.w).Adj x y → _
    rintro ((e|e)|e)
    · exact (Set.disjoint_left.mp away e.left_mem_support hx).elim
    · exact (fixed x hx y hy).mp e
    · have hx' := (P.movable.graph_matching _).inside e
      rw [P.endpoints] at hx'
      exact (Set.disjoint_left.mp off (P.included hx') hx).elim
  · exact fun e ↦ .inl (.inr ((fixed x hx y hy).mpr e))

end VTHam.Front
