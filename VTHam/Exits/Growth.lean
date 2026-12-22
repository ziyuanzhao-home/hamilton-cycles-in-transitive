import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
An integral version of the level count. With K = floor (D / 2),
each ancestor j of a rejected extension of level i contributes at
most K^(i-j) vertices. The resulting total loss obeys a first order
recurrence, so no infinite sum is needed.
-/

namespace VTHam.Exits.Short

open Finset

variable {D i j M : ℕ}

lemma volume_bound (d : 8 ≤ D) (le : j ≤ i) :
    (D ^ 10) ^ ((i + 1 - j) / 100) ≤ (D / 2) ^ (i - j) := by
  have d' : D ≤ (D / 2) ^ 2 := by
    have h := Nat.mul_le_mul_right (D / 2) (show 3 ≤ D / 2 by omega)
    rw [sq]
    omega
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left d' _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

def loss (n : ℕ → ℕ) (D i : ℕ) := ∑ j ∈ range (i + 1), (D / 2) ^ (i - j) * n j

lemma loss_succ (n : ℕ → ℕ) (D i : ℕ) :
    loss n D (i + 1) = D / 2 * loss n D i + n (i + 1) := by
  unfold loss
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have le : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [show i + 1 - j = (i - j) + 1 by omega, pow_succ', mul_assoc]

theorem growth (n : ℕ → ℕ) (d : 8 ≤ D) (init : 1 ≤ n 0)
    (hi : ∀ j, n j ≤ M)
    (step : ∀ i ≤ Nat.log 2 M, (2 * D - 1) * n i ≤ n (i + 1) + loss n D i) :
    False := by
  have grow (i) (bound : i ≤ Nat.log 2 M + 1) :
      loss n D i ≤ 2 * n i ∧ 2 ^ i ≤ n i := by
    induction i with
    | zero =>
      simp only [loss, Nat.zero_add, sum_range_one, Nat.sub_zero, pow_zero, one_mul]
      omega
    | succ i ih =>
      have lt : i ≤ Nat.log 2 M := by omega
      obtain ⟨l, p⟩ := ih (by omega)
      have many := (Nat.mul_le_mul_right (n i) (show D + 3 ≤ 2 * D - 1 by omega)).trans
        (step i lt)
      rw [Nat.add_mul] at many
      have low : D * n i ≤ n (i + 1) := by omega
      constructor
      · rw [loss_succ]
        have h := Nat.mul_le_mul_left (D / 2) l
        rw [← Nat.mul_assoc] at h
        have h' := h.trans ((Nat.mul_le_mul_right (n i)
          (show D / 2 * 2 ≤ D by omega)).trans low)
        omega
      · rw [pow_succ']
        exact (Nat.mul_le_mul (by omega) p).trans low
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).not_ge
    ((grow _ le_rfl).2.trans (hi _))

end VTHam.Exits.Short
