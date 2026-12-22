import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The two families use the same class size. The indices below give an
actual finite class set on each side, independent of the input graph.
A slot is one class. The cases b = 1 and b = 2 are the original
bipartition and the bipartite double cover, respectively.
-/

namespace VTHam.Widths

noncomputable section

open scoped Classical

def h : ℕ := 60

def steps (ℓ : ℕ) := ℓ * (ℓ ^ 2 + 1)

/-- False indexes A and true indexes B. -/
def rows (ℓ : ℕ) : Bool → ℕ
  | false => ℓ
  | true => ℓ ^ 2

abbrev Row (ℓ : ℕ) := Fin ℓ ⊕ Fin (ℓ ^ 2)
abbrev SwitchRow (ℓ : ℕ) := Fin ℓ × Fin h
abbrev Slice (ℓ : ℕ) := Fin 2 × SwitchRow ℓ
abbrev Reserve (ℓ : ℕ) := (Unit ⊕ (Fin 15 × Fin 64)) × Slice ℓ

/-- The four summands are the columns, ordinary layers, gates and reserve. -/
abbrev Slot (ℓ : ℕ) :=
  (Fin (steps ℓ + 1) × Row ℓ) ⊕
  (Row ℓ × Fin h) ⊕
  (Fin (ℓ ^ 2) × Fin (h ^ 2)) ⊕ Reserve ℓ

def row {ℓ : ℕ} (s : Bool) : Fin (rows ℓ s) → Row ℓ :=
  match s with
  | false => .inl
  | true => .inr

lemma row_inj {ℓ : ℕ} (s : Bool) : Function.Injective (@row ℓ s) := by
  cases s <;> intro i j he <;> injection he

lemma row_side {ℓ : ℕ} {s t : Bool} {i : Fin (rows ℓ s)} {j : Fin (rows ℓ t)}
    (he : row s i = row t j) : s = t := by
  cases s <;> cases t <;> first | rfl | cases he

lemma rows_bounds {ℓ : ℕ} (hℓ : 0 < ℓ) (s : Bool) :
    ℓ ≤ rows ℓ s ∧ rows ℓ s ≤ ℓ ^ 2 := by
  have he : ℓ ≤ ℓ ^ 2 := by nlinarith
  cases s <;> simp [rows, he]

lemma card_reserve (ℓ : ℕ) :
    Fintype.card (Reserve ℓ) = 1922 * (h * ℓ) := by
  simp only [Reserve, Slice, SwitchRow, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit]
  ring

lemma card_slot (ℓ : ℕ) :
    Fintype.card (Slot ℓ) =
      (steps ℓ + 1) * (ℓ + ℓ ^ 2) + (ℓ + ℓ ^ 2) * h +
        ℓ ^ 2 * h ^ 2 + 1922 * (h * ℓ) := by
  simp only [Slot, Row, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Reserve, Slice, SwitchRow, Fintype.card_unit]
  ring

lemma card_slot_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < Fintype.card (Slot ℓ) := by
  rw [card_slot]
  unfold h
  positivity

def denom (ℓ b : ℕ) := Fintype.card (Slot ℓ) * b

def unitWidth (ℓ b : ℕ) : ℝ := (denom ℓ b : ℝ)⁻¹

def width {ℓ : ℕ} (b : ℕ) (S : Finset (Slot ℓ)) : ℝ :=
  (S.card : ℝ) * unitWidth ℓ b

def z (ℓ b : ℕ) := (h : ℝ) * ℓ * unitWidth ℓ b

def rho (ℓ b : ℕ) := 1922 * z ℓ b

def receiving (ℓ b : ℕ) (s : Bool) := (rows ℓ s : ℝ) * unitWidth ℓ b

variable {ℓ b : ℕ}

lemma denom_pos (hℓ : 0 < ℓ) (hb : 0 < b) : 0 < denom ℓ b :=
  Nat.mul_pos (card_slot_pos hℓ) hb

lemma unitWidth_pos (hℓ : 0 < ℓ) (hb : 0 < b) : 0 < unitWidth ℓ b := by
  have := denom_pos hℓ hb
  unfold unitWidth
  positivity

lemma width_sum (b : ℕ) (S : Finset (Slot ℓ)) :
    ∑ _i ∈ S, unitWidth ℓ b = width b S := by
  rw [Finset.sum_const, nsmul_eq_mul, width]

lemma total (hℓ : 0 < ℓ) (hb : 0 < b) :
    width b (Finset.univ : Finset (Slot ℓ)) = 1 / b := by
  have hc := card_slot_pos hℓ
  rw [width, Finset.card_univ, unitWidth, denom, Nat.cast_mul]
  field_simp

lemma width_pos (hℓ : 0 < ℓ) (hb : 0 < b) {S : Finset (Slot ℓ)} (hs : S.Nonempty) :
    0 < width b S := by
  exact mul_pos (by exact_mod_cast Finset.card_pos.mpr hs) (unitWidth_pos hℓ hb)

lemma width_le (hℓ : 0 < ℓ) (hb : 0 < b) (S : Finset (Slot ℓ)) :
    width b S ≤ 1 := calc
  _ ≤ width b (Finset.univ : Finset (Slot ℓ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S)
      (unitWidth_pos hℓ hb).le
  _ = 1 / b := total hℓ hb
  _ ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hb)

/-- All quotas are exactly k, including for overlapping requests. -/
lemma quota (hℓ : 0 < ℓ) (hb : 0 < b) (k : ℕ) :
    (∑ _i : Slot ℓ, k) * b = k * denom ℓ b ∧
    (k : ℝ) = unitWidth ℓ b * ((k * denom ℓ b : ℕ) : ℝ) ∧
    ∀ S : Finset (Slot ℓ),
      ((∑ _i ∈ S, k : ℕ) : ℝ) = width b S * ((k * denom ℓ b : ℕ) : ℝ) := by
  have hD := denom_pos hℓ hb
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, denom]
    ring
  · rw [unitWidth, Nat.cast_mul]
    field_simp
  · intro S
    rw [Finset.sum_const, smul_eq_mul, width, unitWidth, Nat.cast_mul, Nat.cast_mul]
    field_simp

/-- Width choices permit arbitrarily large even block sizes and quotas. -/
lemma large_quotas (hℓ : 0 < ℓ) (hb : 0 < b) (N : ℕ) :
    ∃ k n : ℕ, N < n ∧ Even k ∧ Even n ∧ 0 < k ∧ n = k * denom ℓ b := by
  let k := 2 * (N+1)
  have hk : Even k := ⟨N+1, by unfold k; omega⟩
  have hk' : k ≤ k * denom ℓ b := Nat.le_mul_of_pos_right k (denom_pos hℓ hb)
  exact ⟨k, k * denom ℓ b, lt_of_lt_of_le (by unfold k; omega) hk', hk,
    hk.mul_right _, by unfold k; omega, rfl⟩

end

end VTHam.Widths
