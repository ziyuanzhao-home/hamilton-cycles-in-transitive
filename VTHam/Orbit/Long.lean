import VTHam.Orbit.Coding
import VTHam.Orbit.Separated

/-!
Long cycles from short walks. The parameter K bounds the length in
steps. For K = k² the inequalities below hold as soon as
k ≤ 2^(11a), D ≤ 2^(2a), and a is sufficiently large compared with L.
-/
noncomputable section
open scoped Classical

namespace VTHam.Orbit
variable {X C : Type*} {S : System X C} {a L k K j h D : ℕ}

theorem bit_space (ha : 161 ≤ a) (hl : L ≤ a) :
    a + 80*a*(L+a) ≤ a^3 := by
  have aa : a ≤ a*a := Nat.le_mul_of_pos_left _ (by omega)
  calc
    _ ≤ a + 80*a*(a+a) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ ≤ 161*(a*a) := by nlinarith
    _ ≤ a*(a*a) := Nat.mul_le_mul_right _ ha
    _ = _ := by ring

theorem enough_codes (ha : 1 ≤ a) (hk : K ≤ 2^(22*a)) (hd : D ≤ 2^(2*a)) :
    8*K * ((K+1)*K*D*D) ≤ 2^(80*a) := by
  have hK : K+1 ≤ 2 * 2^(22*a) := by
    have : 0 < 2^(22*a) := by positivity
    omega
  calc
    _ ≤ 8*2^(22*a) * ((2*2^(22*a))*2^(22*a)*2^(2*a)*2^(2*a)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hk)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK hk) hd) hd)
    _ = 2^(4+70*a) := by
      rw [pow_add, show 70*a = 22*a + 22*a + 22*a + 2*a + 2*a by omega]
      simp only [pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The two properties required by the subsequent cutting and opening
arguments. -/
structure Long (S : System X C) (u : C → Bool) (a K : ℕ) : Prop where
  separated : S.Separated u a K
  period : ∀ x : X, ∀ n, 0 < n → n ≤ K → (S.step u)^[n] x ≠ x

theorem long_cycles [Finite C] [Finite X]
    (hs : S.Short a (a^3)) (dense : S.Dense L) (no : Numbering S D)
    (ha : 161 ≤ a) (hl : L ≤ a) (low : a ≤ k)
    (high : k ≤ 2^(11*a)) (hd : D ≤ 2^(2*a)) :
    ∃ u, Long S u a (k^2) := by
  let P : Plan S a (a^3) L (80*a) D :=
    ⟨by omega, hs, dense, bit_space ha hl, no⟩
  have high' : k^2 ≤ 2^(22*a) := by
    rw [show 22*a = (11*a)*2 by omega, pow_mul]
    exact Nat.pow_le_pow_left high 2
  have pos : 0 < k := by omega
  obtain ⟨u,hu⟩ := P.choose (K := k^2) (by positivity) (by omega)
    (enough_codes (by omega) high' hd)
  have sm : a ≤ 2 * a^3 := by
    have : a ≤ a^3 := Nat.le_self_pow (by decide) _
    omega
  have good : S.Separated u a (k^2) := System.separated hs sm hu
  exact ⟨u,good,good.no_close (by omega) (by rw [sq]; exact Nat.mul_le_mul low low)⟩

end VTHam.Orbit
