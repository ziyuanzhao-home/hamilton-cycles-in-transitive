import VTHam.Exits.Packing

/-!
Evaluate the inequalities for the two Hall selections with
g = log M / 25 and D₀ = ceil (1000 q / ε). Only ε is needed to fix
the minimum-degree threshold and the packet constant. In particular
neither of these parameters depends on M.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal.MakeSwitch
open scoped Classical

universe u

noncomputable def packetCoeff (d : ℕ) : ℝ :=
  2 * (coefficient (denominator (8 * d)) : ℝ) * (50 / Real.log 2) ^ 4

lemma packetCoeff_pos (d : ℕ) : 0 < packetCoeff d := by
  have ha : 0 < coefficient (denominator (8 * d)) := by unfold coefficient; omega
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold packetCoeff
  positivity

lemma packetBound_real (d M : ℕ) (hM : 8 ≤ M) :
    packetBound d M ≤ ⌈packetCoeff d * (Real.log M / 25) ^ 4⌉₊ := by
  have hM' : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have l : Real.log (8 * M) ≤ 2 * Real.log M := by
    rw [Real.log_mul (by norm_num) (by linarith : (M : ℝ) ≠ 0)]
    linarith [Real.log_le_log (by norm_num) hM']
  have bound : (Nat.log 2 M : ℝ) + 1 ≤ 50 / Real.log 2 * (Real.log M / 25) := calc
    _ ≤ Real.log (8 * M) / Real.log 2 := binary_bound (by omega)
    _ ≤ (2 * Real.log M) / Real.log 2 :=
      div_le_div_of_nonneg_right l (Real.log_pos (by norm_num)).le
    _ = _ := by ring
  have small : (packetBound d M : ℝ) ≤ packetCoeff d * (Real.log M / 25) ^ 4 := by
    unfold packetBound armBound packetCoeff
    push_cast
    rw [← mul_assoc, mul_assoc (2 * (_ : ℝ)), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound 4) (by positivity)
  exact_mod_cast small.trans (Nat.le_ceil _)

lemma degree_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ q : ℕ, 0 < q → 2 * ⌈1000 * q / ε⌉₊ ≤ d * q := by
  obtain ⟨d, hd⟩ := exists_nat_gt (2000 / ε + 2)
  have hd' : (0 : ℝ) < d := lt_trans (by positivity) hd
  refine ⟨d, by exact_mod_cast hd', ?_⟩
  intro q hq
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have step : (2 : ℝ) * ⌈1000 * q / ε⌉₊ ≤ (d : ℝ) * q := calc
    _ ≤ 2 * (1000 * q / ε + 1) :=
      mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (by norm_num)
    _ ≤ 2 * (1000 * q / ε + q) := by linarith
    _ = (2000 / ε + 2) * q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd.le (by positivity)
  exact_mod_cast step

/-- With these constants it suffices to use a packet of size
ceil (C g^4), without a separate hypothesis on its minimum size. -/
theorem pack_at_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (Z : Set V) {q M : ℕ},
      q₀ ≤ q → 8 ≤ M →
      (∀ x ∈ Z, (G.neighborSet x ∩ Z).ncard ≤ 2 * ⌈1000 * q / ε⌉₊) →
      ∃ P : PacketPacking G Z ⌈C * (Real.log M / 25) ^ 4⌉₊, NoPatch G P.uncovered M q := by
  obtain ⟨d, hd, ratio⟩ := degree_ratio hε
  obtain ⟨m, hm⟩ := pack_switches.{u} d hd
  refine ⟨packetCoeff d, m + 1, packetCoeff_pos d, ?_⟩
  intro V inst G Z q M hq hM high
  exact hm G Z (by omega) (packetBound_real d M hM)
    (fun x hx ↦ (high x hx).trans (ratio q (by omega)))

/-- Every segment of at least floor (g^10) choices suffices for the
9B² condition in the two Hall applications. -/
lemma segment_room {C g : ℝ} (hC : 0 < C) (hg : 3 * (C + 1) ≤ g) :
    9 * ⌈C * g ^ 4⌉₊ ^ 2 ≤ ⌊g ^ 10⌋₊ := by
  have pos : 1 ≤ g := by linarith
  have nn : 0 ≤ g := by linarith
  have cap : (3 : ℝ) * ⌈C * g ^ 4⌉₊ ≤ g ^ 5 := calc
    _ ≤ 3 * (C * g ^ 4 + 1) :=
      mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (by norm_num)
    _ ≤ 3 * (C + 1) * g ^ 4 := by linarith [one_le_pow₀ pos (n := 4)]
    _ ≤ g * g ^ 4 := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by ring
  apply Nat.le_floor
  push_cast
  calc
    _ = ((3 : ℝ) * ⌈C * g ^ 4⌉₊) ^ 2 := by ring
    _ ≤ (g ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) cap 2
    _ = _ := by ring

end VTHam.Exits
