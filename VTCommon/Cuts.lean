/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Basic

/-!
# Rounding an almost binary function

A degree bound guarantees that every vertex has a neighbour with small error.
The bit on such a neighbour is then forced throughout each component.
-/

noncomputable section

namespace VT73

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

private lemma count_bad (f g : V → ℝ) {E : ℝ} (high : ∑ z, (f z - g z)^2 ≤ 4*E)
    (S : Finset V) (bad : ∀ z ∈ S, 1/8 ≤ |f z - g z|) :
    (S.card : ℝ) ≤ 256 * E := by
  have lower (z : V) (hz : z ∈ S) : (1:ℝ)/64 ≤ (f z - g z)^2 := by
    have t := pow_le_pow_left₀ (by norm_num) (bad z hz) 2
    rw [sq_abs] at t
    norm_num at t
    linarith only [t]
  have total : ∑ _z ∈ S, (1:ℝ)/64 ≤ 4*E :=
    (sum_le_sum lower).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => sq_nonneg _)).trans high)
  rw [sum_const, nsmul_eq_mul] at total
  linarith only [total]

theorem smallcuts {G : SimpleGraph V} (conn : G.Connected) (f g : V → ℝ)
    (bin : ∀ z, f z = 0 ∨ f z = 1) {E : ℝ}
    (high : ∑ z, (f z - g z)^2 ≤ 4 * E)
    (deg : ∀ x, 256 * E < (G.neighborSet x).ncard)
    (edge : ∀ x y, G.Adj x y → |g x - g y| ≤ 1/8) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      ((univ.filter fun z => f z ≠ b).card : ℝ) ≤ 256 * E := by
  have witness (x : V) : ∃ y, G.Adj x y ∧ |f y - g y| < 1/8 := by
    by_contra! none
    let S := univ.filter (G.Adj x)
    have eq : ↑S = G.neighborSet x := by ext y; simp [S]
    have cap := count_bad f g high S (fun y hy => none y (mem_filter.mp hy).2)
    rw [← Set.ncard_coe_finset, eq] at cap
    exact (deg x).not_ge cap
  choose w link small using witness
  have close (x : V) : |f (w x) - g x| ≤ 1/4 := by
    have e := edge _ _ (link x).symm
    linarith only [abs_sub_le (f (w x)) (g (w x)) (g x), small x, e]
  have agree {x y : V} (xy : G.Adj x y) : f (w x) = f (w y) := by
    have a := abs_le.mp (close x)
    have b := abs_le.mp (close y)
    have c := abs_le.mp (edge _ _ xy)
    rcases bin (w x) with u|u <;> rcases bin (w y) with v|v <;>
      linarith only [a.1, a.2, b.1, b.2, c.1, c.2, u, v]
  obtain ⟨o⟩ := conn.nonempty
  have same (x : V) : f (w o) = f (w x) := by
    induction (reachable_iff_reflTransGen o x).mp (conn.preconnected o x) with
    | refl => rfl
    | tail _ xy ih => exact ih.trans (agree xy)
  refine ⟨_, bin (w o), count_bad f g high _ ?_⟩
  intro z hz
  have ne := (mem_filter.mp hz).2
  rw [same z] at ne
  have sep : |f z - f (w z)| = 1 := by
    rcases bin z with a|a <;> rcases bin (w z) with b|b <;> simp [a,b] at ne ⊢
  linarith only [abs_sub_le (f z) (g z) (f (w z)), sep, close z,
    abs_sub_comm (g z) (f (w z))]

end VT73
