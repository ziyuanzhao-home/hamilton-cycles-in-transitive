import VTHam.Orbit.Forks
import VTHam.Orbit.Long
import Mathlib.Data.Set.Card

/-!
The long cycle lemma, stated directly in terms of the possible short
walks, the largest name class and the maximum gap between queries.
-/
noncomputable section
open scoped Classical

namespace VTHam.Orbit

variable {X C : Type*} [Finite X] [Finite C] {S : System X C}
  {a L k D : ℕ}

theorem numbering (S : System X C) (bound : ∀ c, {x | S.name x = c}.ncard ≤ D) :
    Nonempty (Numbering S D) := by
  have hc (c : C) : Nonempty ({x // S.name x = c} ↪ Fin D) := by
    let _ := Fintype.ofFinite {x // S.name x = c}
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact bound c
  let f (c) := Classical.choice (hc c)
  refine ⟨⟨fun x ↦ f (S.name x) ⟨x,rfl⟩, ?_⟩⟩
  intro x y eq num
  have same : f (S.name x) ⟨y,eq.symm⟩ = f (S.name y) ⟨y,rfl⟩ := by
    have h : (⟨S.name x,eq.symm⟩ : {c : C // S.name y = c}) = ⟨S.name y,rfl⟩ :=
      Subtype.ext eq
    exact congrArg (fun z : {c : C // S.name y = c} ↦ f z.val ⟨y,z.property⟩) h
  exact congrArg Subtype.val ((f (S.name x)).injective (num.trans same.symm))

theorem long_of_short {A : Links S}
    (safe : A.Safe a (a^3)) (dense : S.Dense L)
    (bound : ∀ c, {x | S.name x = c}.ncard ≤ D)
    (ha : 161 ≤ a) (hl : L ≤ a) (low : a ≤ k)
    (high : k ≤ 2^(11*a)) (hd : D ≤ 2^(2*a)) :
    ∃ u, Long S u a (k^2) := by
  obtain ⟨no⟩ := numbering S bound
  exact long_cycles (Links.to_short safe) dense no ha hl low high hd

#print axioms long_of_short

end VTHam.Orbit
