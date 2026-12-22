import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
The counting form of Hall's theorem used in the proof of the list lemma.
-/
noncomputable section

open Set
open scoped Classical

namespace VTHam.Routing

variable {A B C : Type*}

/-- The union of the lists with indices in s. -/
def collect (L : A → Set B) (s : Set A) : Set B :=
  {y | ∃ i ∈ s, y ∈ L i}

@[simp] lemma mem_collect {L : A → Set B} {s : Set A} {y : B} :
    y ∈ collect L s ↔ ∃ i ∈ s, y ∈ L i := Iff.rfl

lemma collect_mono {L : A → Set B} {s t : Set A} (hst : s ⊆ t) :
    collect L s ⊆ collect L t := by
  rintro y ⟨i, hi, h⟩
  exact ⟨i, hst hi, h⟩

lemma collect_card [Finite A] (L : A → Set B) (s : Set A)
    {b : ℕ} (h : ∀ i ∈ s, (L i).ncard ≤ b) [Finite B] :
    (collect L s).ncard ≤ b * s.ncard := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    have h0 : collect L ∅ = ∅ := by ext; simp
    simp [h0]
  | @insert i s hi hs ih =>
    have e : collect L (insert i s) = L i ∪ collect L s := by
      ext y
      simp [or_and_right, exists_or]
    rw [e, Set.ncard_insert_of_notMem hi, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact le_trans (Set.ncard_union_le _ _)
      (Nat.add_le_add (h i (Set.mem_insert _ _))
        (ih (fun j hj ↦ h j (Set.mem_insert_of_mem i hj))))

theorem hall [Finite A] [Finite B] (L : A → Set B)
    (h : ∀ s, s.ncard ≤ (collect L s).ncard) :
    ∃ f : A → B, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  let t : A → Finset B := fun i ↦ (L i).toFinite.toFinset
  have hc : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    have e : collect L (s : Set A) = (↑(s.biUnion t) : Set B) := by
      ext y
      simp [t]
    simpa only [e, Set.ncard_coe_finset] using h (s : Set A)
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  exact ⟨f, hf, fun i ↦ by simpa [t] using hm i⟩

lemma split_card [Finite A] [Finite B] (s : Set (A ⊕ B)) :
    s.ncard = (Sum.inl ⁻¹' s).ncard + (Sum.inr ⁻¹' s).ncard := by
  let a : Set A := Sum.inl ⁻¹' s
  let b : Set B := Sum.inr ⁻¹' s
  have eq : s = Sum.inl '' a ∪ Sum.inr '' b := by
    ext x
    cases x <;> simp [a, b]
  have hd : Disjoint (Sum.inl '' a : Set (A ⊕ B)) (Sum.inr '' b) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩
    cases hy
  calc
    s.ncard = (Sum.inl '' a ∪ Sum.inr '' b : Set (A ⊕ B)).ncard := congrArg ncard eq
    _ = a.ncard + b.ncard := by
      rw [Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]

end VTHam.Routing
