import VTHam.Widths.Requests

/-!
The two requests for a step receive disjoint sides. A slot on a given
side occurs in at most two step requests, even before the insertion
steps are removed. Indices of insertion steps start at zero in Lean.
-/

namespace VTHam.Widths
noncomputable section
open scoped Classical

variable {ℓ b : ℕ}

abbrev Step (ℓ : ℕ) := Fin (steps ℓ) × Bool

def step (hℓ : 0 < ℓ) (s : Bool) (k : Step ℓ) : Request ℓ :=
  Request.opposite (U := column s k.1.castSucc) (W := column s k.1.succ)
    (by rw [card_column]; exact hℓ.trans_le (rows_bounds hℓ s).1)
    (by rw [card_column, card_column]) k.2

lemma step_mass (hℓ : 0 < ℓ) (s : Bool) (k : Step ℓ) :
    (step hℓ s k).mass b = receiving ℓ b s := by
  rw [step, Request.mass_opposite, column_width]

lemma step_apart (hℓ : 0 < ℓ) (s : Bool) (j : Fin (steps ℓ)) :
    (step hℓ s (j,false)).Apart (step hℓ s (j,true)) := by
  apply Request.opposite_apart
  apply Block.disjoint
  intro he
  have hh : j.val = j.val + 1 :=
    congrArg Fin.val (Block.column.inj he).2
  omega

lemma step_cover (hℓ : 0 < ℓ) (s t : Bool) (j : Fin (steps ℓ)) :
    (step hℓ s (j,false)).slots t ∪ (step hℓ s (j,true)).slots t =
      column s j.castSucc ∪ column s j.succ :=
  Request.opposite_cover _ _ _

lemma step_unique (hℓ : 0 < ℓ) (s t : Bool) {k k' : Step ℓ} (he : k.2 = k'.2)
    {x : Slot ℓ} (hx : x ∈ (step hℓ s k).slots t) (hx' : x ∈ (step hℓ s k').slots t) :
    k = k' := by
  rw [step, Request.slots_opposite, he] at hx
  rw [step, Request.slots_opposite] at hx'
  refine Prod.ext ?_ he
  by_cases e : k'.2 = t
  · rw [ite_eq_left e, column, Block.mem_cells] at hx hx'
    have hval := congrArg Fin.val (Block.column.inj (hx.symm.trans hx')).2
    exact Fin.ext hval
  · rw [ite_eq_right e, column, Block.mem_cells] at hx hx'
    exact Fin.succ_injective _ (Block.column.inj (hx.symm.trans hx')).2

lemma at_most_two (hℓ : 0 < ℓ) (s t : Bool) (x : Slot ℓ) (I : Finset (Step ℓ)) :
    (I.filter (fun k => x ∈ (step hℓ s k).slots t)).card ≤ 2 := by
  let S := I.filter (fun k => x ∈ (step hℓ s k).slots t)
  have hinj : Function.Injective (fun k : S => k.val.2) := by
    intro k k' he
    exact Subtype.ext (step_unique hℓ s t he
      (Finset.mem_filter.mp k.property).2 (Finset.mem_filter.mp k'.property).2)
  exact (Fintype.card_coe S).symm.le.trans
    ((Fintype.card_le_of_injective _ hinj).trans_eq Fintype.card_bool)

def insertion (hℓ : 0 < ℓ) (i : Fin (ℓ ^ 2)) : Fin (steps ℓ) :=
  ⟨ℓ * (i.val + 1) - 1, by
    have hl := Nat.mul_le_mul_left ℓ (show i.val+1 ≤ ℓ^2 from i.isLt)
    rw [steps, Nat.mul_add ℓ (ℓ ^ 2), Nat.mul_one]
    omega⟩

lemma insertion_right (hℓ : 0 < ℓ) (i : Fin (ℓ ^ 2)) :
    (insertion hℓ i).succ.val = ℓ * (i.val + 1) := by
  have hp : 0 < ℓ * (i.val + 1) := Nat.mul_pos hℓ (Nat.succ_pos _)
  exact Nat.sub_add_cancel hp

lemma insertion_before (hℓ : 0 < ℓ) (i : Fin (ℓ ^ 2)) :
    (insertion hℓ i).succ.val + ℓ ≤ steps ℓ := by
  rw [insertion_right, steps, Nat.mul_add ℓ (ℓ^2), Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left ℓ i.isLt) _

lemma insertion_gap (hℓ : 0 < ℓ) {i j : Fin (ℓ ^ 2)} (hij : i < j) :
    (insertion hℓ i).val + ℓ ≤ (insertion hℓ j).val := by
  have e : (insertion hℓ i).succ.val + ℓ ≤ (insertion hℓ j).succ.val := by
    rw [insertion_right, insertion_right, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hij)
  simp only [Fin.val_succ] at e
  omega

lemma insertion_iff (hℓ : 0 < ℓ) (j : Fin (steps ℓ)) :
    ℓ ∣ j.succ.val ↔ j.succ.val = steps ℓ ∨ ∃ i, insertion hℓ i = j := by
  constructor
  · rintro ⟨k, hk⟩
    have hpos : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega, Nat.mul_zero, Fin.val_succ] at hk
      omega
    have hmax : k ≤ ℓ ^ 2 + 1 := by
      apply Nat.le_of_mul_le_mul_left _ hℓ
      rw [← hk]
      exact j.isLt
    by_cases he : k = ℓ ^ 2 + 1
    · exact Or.inl (by rw [hk, he, steps])
    let i : Fin (ℓ ^ 2) := ⟨k-1,by omega⟩
    right
    refine ⟨i, Fin.succ_injective _ (Fin.ext ?_)⟩
    rw [insertion_right, hk, show i.val + 1 = k by unfold i; simp only; omega]
  · rintro (he | ⟨i,rfl⟩)
    · rw [he, steps]
      exact dvd_mul_right _ _
    rw [insertion_right]
    exact dvd_mul_right _ _

lemma last_outside (hℓ : 0 < ℓ) (s : Bool) (i : Fin (ℓ ^ 2)) (j : Fin (rows ℓ s)) :
    Disjoint (last s j) (column s (insertion hℓ i).castSucc ∪
      column s (insertion hℓ i).succ) := by
  have hb := insertion_before hℓ i
  simp only [Fin.val_succ] at hb
  apply Disjoint.mono_left (last_subset _ _)
  apply Finset.disjoint_union_right.mpr
  constructor <;> apply Block.disjoint <;> intro he <;>
    have hval := congrArg Fin.val (Block.column.inj he).2 <;>
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hval <;> omega

end

end VTHam.Widths
