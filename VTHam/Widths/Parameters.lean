import VTHam.Widths.Costs
import VTHam.Exits.Bounds
import Mathlib.Data.Nat.Sqrt

/-!
Ordering the constants. The threshold on q is independent of ℓ and
of the size of the input. The column threshold can then be chosen for
any positive enlargement constant β.
-/

namespace VTHam.Widths

open VTHam.Exits

lemma choose_length {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    ∃ ℓ : ℕ, N ≤ ℓ ∧ Sized β ℓ := by
  obtain ⟨a,ha⟩ := exists_nat_gt (3000000 / β)
  let ℓ := 2 * (a + N + 1000000)
  have he : Even ℓ := ⟨a + N + 1000000, by unfold ℓ; omega⟩
  have hle : (a : ℝ) ≤ ℓ := by exact_mod_cast (show a ≤ ℓ by unfold ℓ; omega)
  refine ⟨ℓ, by unfold ℓ; omega, he, by unfold ℓ; omega, ?_⟩
  rw [mul_comm, ← div_le_iff₀ hβ]
  exact ha.le.trans hle

lemma sqrt_scale {q : ℕ} (hq : 324 ≤ q) :
    8 ≤ q.sqrt ∧ 2 * q.sqrt ≤ q ∧ q ^ 4 + 1 ≤ q.sqrt ^ 10 := by
  have d : 18 ≤ q.sqrt := Nat.le_sqrt.mpr hq
  have low : q.sqrt ^ 2 ≤ q := Nat.sqrt_le' _
  have high : q < 4 * q.sqrt ^ 2 := calc
    q < (q.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' q
    _ ≤ (2 * q.sqrt) ^ 2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  have hpow : 4 ^ 4 ≤ q.sqrt ^ 2 := by
    exact le_trans (by decide : 4 ^ 4 ≤ 18 ^ 2) (Nat.pow_le_pow_left d _)
  refine ⟨by omega, ?_, ?_⟩
  · exact le_trans (by nlinarith : 2 * q.sqrt ≤ q.sqrt ^ 2) low
  · change q ^ 4 < q.sqrt ^ 10
    calc
      _ < (4 * q.sqrt ^ 2) ^ 4 := Nat.pow_lt_pow_left high (by decide)
      _ = 4 ^ 4 * q.sqrt ^ 8 := by ring
      _ ≤ q.sqrt ^ 2 * q.sqrt ^ 8 := Nat.mul_le_mul_right _ hpow
      _ = _ := by ring

noncomputable def D₀ (ε : ℝ) (q : ℕ) := ⌈1000 * q / ε⌉₊

noncomputable def baseDegree (ε : ℝ) (q t T : ℕ) :=
  2 * D₀ ε q + 2*t + 2*T + 10

/-- The constant A bounds the number of support incidences at a vertex,
not the total number of supports in the table. -/
lemma choose_degree {ε : ℝ} (hε : 0 < ε) (t T A N : ℕ) :
    ∃ q₀ : ℕ, N ≤ q₀ ∧ ∀ q, q₀ ≤ q →
      8 ≤ Nat.sqrt q ∧ 2 * Nat.sqrt q ≤ q ∧
      A * baseDegree ε q t T ≤ q ^ 4 ∧ q ^ 4 + 1 ≤ Nat.sqrt q ^ 10 := by
  obtain ⟨d,-,hd⟩ := degree_ratio hε
  let c := 2*t + 2*T + 10
  let q₀ := N + 324 + A * (d+c)
  refine ⟨q₀, by unfold q₀; omega, ?_⟩
  intro q hq
  have h : 324 ≤ q := by unfold q₀ at hq; omega
  obtain ⟨hs,hl,hu⟩ := sqrt_scale h
  refine ⟨hs,hl,?_,hu⟩
  have bound : baseDegree ε q t T ≤ (d+c) * q := calc
    _ = 2 * ⌈1000 * q / ε⌉₊ + c := by unfold baseDegree D₀ c; ring
    _ ≤ d*q + c*q := Nat.add_le_add (hd _ (by omega)) (Nat.le_mul_of_pos_right c (by omega))
    _ = _ := by ring
  calc
    _ ≤ A * ((d+c)*q) := Nat.mul_le_mul_left _ bound
    _ = (A*(d+c))*q := by ring
    _ ≤ q*q := Nat.mul_le_mul_right _ (by unfold q₀ at hq; omega)
    _ = q^2 := by ring
    _ ≤ q^4 := Nat.pow_le_pow_right (by omega) (by decide)

end VTHam.Widths
