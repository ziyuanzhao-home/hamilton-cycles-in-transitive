import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A2. Sum of coordinate influences for a finite sum of squares

The argument uses only elimination of one variable at a time. The residual
linear forms may be dependent and are allowed to vanish.
-/

noncomputable section
open Finset
open scoped Classical

namespace VTHam.Layers.Influence

variable {I V : Type*} [Fintype I] [Fintype V]

abbrev Row (V : Type*) := (V → ℝ) →ₗ[ℝ] ℝ

def mass (L : I → Row V) (f : V → ℝ) := ∑ i, (L i f)^2

lemma mass_nonneg (L : I → Row V) (f : V → ℝ) : 0 ≤ mass L f := by
  unfold mass
  exact Finset.sum_nonneg (fun i _ => pow_two_nonneg (L i f))

lemma sq_le_mass (L : I → Row V) (f : V → ℝ) (i : I) : (L i f)^2 ≤ mass L f :=
  single_le_sum (f := fun j => (L j f)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

private lemma two_terms {h A s r : ℝ} (hn : 0 ≤ h) (an : 0 ≤ A)
    (sp : 0 < s) (cap : r^2 ≤ h*A) (c t : ℝ) :
    (c*t+r)^2 ≤ (c^2/s+h)*(s*t^2+A) := by
  have aux : 0 ≤ c^2*A - 2*s*t*c*r + h*(s*t)^2 := by
    rcases eq_or_lt_of_le an with eq|ap
    · have z : r = 0 := by nlinarith only [cap, eq, sq_nonneg r, congrArg (h * ·) eq]
      rw [← eq, z]
      simp only [mul_zero, sub_zero, zero_add]
      exact mul_nonneg hn (sq_nonneg _)
    · apply (mul_le_mul_iff_left₀ ap).mp
      linarith only [sq_nonneg (c*A-s*t*r),
        mul_nonneg (sq_nonneg (s*t)) (sub_nonneg.mpr cap)]
  apply (mul_le_mul_iff_left₀ sp).mp
  rw [mul_right_comm (c^2/s+h), add_mul, div_mul_cancel₀ _ sp.ne']
  linarith only [aux, mul_nonneg sp.le (sub_nonneg.mpr cap)]

private theorem onSupport (S : Finset V) (L : I → Row V) :
    ∃ h : I → ℝ, (∀ i, 0 ≤ h i) ∧ (∑ i, h i) ≤ (S.card:ℝ) ∧
      ∀ f : V → ℝ, (∀ j, j ∉ S → f j = 0) → ∀ i, (L i f)^2 ≤ h i * mass L f := by
  induction S using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    intro f hf i
    have ef : f = 0 := funext fun j => hf j (notMem_empty j)
    simp [ef]
  | @insert j S out ih =>
    let e : V → ℝ := Pi.single j 1
    let a (i : I) : ℝ := L i e
    let s := mass L e
    have sn : 0 ≤ s := mass_nonneg _ _
    have kill (M : I → Row V) (mz : ∀ i, M i e = 0) :
        ∃ h : I → ℝ, (∀ i, 0 ≤ h i) ∧ (∑ i, h i) ≤ (S.card:ℝ) ∧
          ∀ f : V → ℝ, (∀ k, k ∉ insert j S → f k = 0) →
            ∀ i, (M i f)^2 ≤ h i * mass M f := by
      obtain ⟨h, hn, total, bound⟩ := ih M
      refine ⟨h, hn, total, ?_⟩
      intro f hf i
      let g := f - f j • e
      have gz (k) (hk : k ∉ S) : g k = 0 := by
        by_cases eq : k = j
        · subst k
          simp [g,e]
        · have zero := hf k (by simp [eq,hk])
          simp [g,e,eq,zero]
      have mg (k) : M k g = M k f := by simp [g, mz]
      simpa only [mass, mg] using bound g gz i
    rw [card_insert_of_notMem out, Nat.cast_add, Nat.cast_one]
    rcases eq_or_lt_of_le sn with eq|sp
    · have zero (i) : L i e = 0 := by
        have le : (L i e)^2 ≤ s := sq_le_mass L e i
        nlinarith only [le, eq]
      obtain ⟨h, hn, total, bound⟩ := kill L zero
      exact ⟨h, hn, total.trans (le_add_of_nonneg_right zero_le_one), bound⟩
    let t : Row V := s⁻¹ • ∑ i, a i • L i
    let M (i : I) : Row V := L i - a i • t
    have te : t e = 1 := by
      change (s⁻¹ • ∑ i, a i • L i : Row V) e = 1
      simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
      have aux : ∑ i, a i * L i e = s := by simp only [a,s,mass,pow_two]
      rw [aux, inv_mul_cancel₀ sp.ne']
    have mt (i) (f : V → ℝ) : M i f = L i f - a i * t f := by simp [M]
    have zero (i) : M i e = 0 := by rw [mt,te,mul_one]; exact sub_self _
    obtain ⟨h, hn, total, bound⟩ := kill M zero
    refine ⟨fun i => a i ^ 2 / s + h i, fun i => add_nonneg
      (div_nonneg (sq_nonneg _) sp.le) (hn _), ?_, ?_⟩
    · rw [sum_add_distrib, ← Finset.sum_div]
      change s / s + ∑ i, h i ≤ _
      rw [div_self sp.ne', add_comm]
      exact add_le_add total le_rfl
    intro f hf i
    have tf : ∑ k, a k * L k f = s * t f := by
      simp only [t, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply,
        ← mul_assoc, mul_inv_cancel₀ sp.ne', one_mul]
    have m : mass M f = mass L f - 2*t f * (∑ k, a k * L k f) + (t f)^2 * s := by
      simp only [mass, s, mt, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [tf] at m
    have split : s*(t f)^2 + mass M f = mass L f := by linarith only [m]
    have org : a i * t f + M i f = L i f := by rw [mt]; ring
    have bnd := two_terms (hn i) (mass_nonneg M f) sp (bound f hf i) (a i) (t f)
    rw [split,org] at bnd
    exact bnd

theorem exists_weights (L : I → Row V) :
    ∃ h : I → ℝ, (∀ i, 0 ≤ h i) ∧ (∑ i, h i) ≤ (Fintype.card V : ℝ) ∧
      ∀ f i, (L i f)^2 ≤ h i * mass L f := by
  obtain ⟨h, hn, total, bound⟩ := onSupport univ L
  exact ⟨h, hn, by simpa using total,
    fun f => bound f (fun j hj => (hj (mem_univ _)).elim)⟩

/-- Apply the trace bound using any lower bounds on the necessary
per-coordinate factors. No positivity of individual row norms is needed. -/
theorem sum_le (L : I → Row V) (cost : I → ℝ)
    (lower : ∀ i c, 0 ≤ c → (∀ f, (L i f)^2 ≤ c * mass L f) → cost i ≤ c) :
    (∑ i, cost i) ≤ (Fintype.card V : ℝ) := by
  obtain ⟨h, hn, total, bound⟩ := exists_weights L
  exact (sum_le_sum (fun i _ => lower i _ (hn i) (fun f => bound f i))).trans total

end VTHam.Layers.Influence
