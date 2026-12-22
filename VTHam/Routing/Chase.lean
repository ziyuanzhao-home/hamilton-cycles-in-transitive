import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose

/-!
Chasing a matching through auxiliary vertices. Only injectivity and finiteness
are used; neither the source set nor the terminal set needs to be finite.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Routing

variable {I R B : Type*}

/-- The left vertices visited when a matching is followed from list i. -/
inductive Visits (f : I ⊕ R → B ⊕ R) (i : I) : I ⊕ R → Prop
  | start : Visits f i (.inl i)
  | step {x : I ⊕ R} {r : R} : Visits f i x → f x = Sum.inr r → Visits f i (.inr r)

variable {f : I ⊕ R → B ⊕ R} {i j : I}

theorem Visits.same (hf : Function.Injective f) {x : I ⊕ R}
    (hi : Visits f i x) (hj : Visits f j x) : i = j := by
  induction hi with
  | start => cases hj; rfl
  | step h he ih =>
    cases hj with
    | step k hq =>
      have eq := hf (hq.trans he.symm)
      subst_vars
      exact ih k

theorem reaches_terminal [Finite R] (hf : Function.Injective f) (i : I) :
    ∃ x, Visits f i x ∧ ∃ b, f x = Sum.inl b := by
  classical
  by_contra! hn
  let S := {r : R | Visits f i (Sum.inr r)}
  have next (x : I ⊕ R) (hx : Visits f i x) :
      ∃ r : S, f x = Sum.inr r.val := by
    cases h : f x with
    | inl b => exact False.elim (hn x hx b h)
    | inr r => exact ⟨⟨r, Visits.step hx h⟩, rfl⟩
  choose g hg using next
  let h : S → S := fun r ↦ g (Sum.inr r.val) r.property
  have inj : Function.Injective h := by
    intro a b e
    have he : f (Sum.inr a.val) = f (Sum.inr b.val) := by
      rw [hg _ a.property, hg _ b.property]
      exact congrArg (fun r : S ↦ (Sum.inr r.val : B ⊕ R)) e
    exact Subtype.ext (Sum.inr.inj (hf he))
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp inj)
    (g (Sum.inl i) Visits.start)
  have he : f (Sum.inr a.val) = f (Sum.inl i) := by
    rw [hg _ a.property, hg _ Visits.start]
    exact congrArg (fun r : S ↦ (Sum.inr r.val : B ⊕ R)) ha
  cases hf he

theorem disjoint_terminals [Finite R] (hf : Function.Injective f) :
    ∃ b : I → B, Function.Injective b ∧
      ∀ i, ∃ x, Visits f i x ∧ f x = Sum.inl (b i) := by
  choose x hx b hb using fun i ↦ reaches_terminal hf i
  refine ⟨b, ?_, fun i ↦ ⟨x i, hx i, hb i⟩⟩
  intro i j h
  have e : x i = x j := hf (by rw [hb i, hb j, h])
  exact Visits.same hf (hx i) (e.symm ▸ hx j)

end VTHam.Routing
