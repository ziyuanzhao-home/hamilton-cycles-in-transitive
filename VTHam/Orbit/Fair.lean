import Chvatal.LocalLemma.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
A counting form of the local lemma for fair bits. Outcomes are counted
with multiplicity, once per bad event that occurs and uses a given bit.
-/
noncomputable section
open Chvatal.LocalLemma
open scoped Classical

namespace VTHam.Orbit
variable {C I : Type*}

abbrev Incidents (bad : I → Set (C → Bool)) (scope : I → Finset C) (c : C) :=
  Σ i : {i // c ∈ scope i}, ↥(bad i.val)

def coins (C : Type*) : ProductLaw (fun _ : C ↦ Bool) where
  mass _ _ := 2⁻¹
  nonneg _ _ := by norm_num
  total _ := by simp

theorem coin_prob [Fintype C] (B : Set (C → Bool)) :
    (coins C).law.prob B = (Nat.card B : ℝ) * (Nat.card (C → Bool) : ℝ)⁻¹ := by
  have h (u : C → Bool) : (coins C).weight u = (Nat.card (C → Bool) : ℝ)⁻¹ := by
    simp [ProductLaw.weight, coins, Nat.card_eq_fintype_card]
  change (∑ u, if u ∈ B then (coins C).weight u else 0) = _
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun u ↦ u ∈ B)).symm

theorem incidence_formula [Fintype C] [Fintype I] (bad : I → Set (C → Bool))
    (scope : I → Finset C) (c : C) :
    load scope (fun i ↦ 2 * (coins C).law.prob (bad i)) c =
      2 * (Nat.card (Incidents bad scope c) : ℝ) * (Nat.card (C → Bool) : ℝ)⁻¹ := by
  let _ := Fintype.ofFinite {i // c ∈ scope i}
  unfold load Incidents
  rw [Nat.card_sigma, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_subtype (testsAt scope c) (p := fun i ↦ c ∈ scope i)
    (by simp [testsAt])]
  simp only [coin_prob, mul_assoc]
  all_goals infer_instance

theorem avoid_by_count [Finite C] [Finite I] {K : ℕ} (hk : 0 < K)
    (bad : I → Set (C → Bool)) (scope : I → Finset C)
    (dep : ∀ i, Depends (Y := fun _ : C ↦ Bool) (bad i) (scope i))
    (used : ∀ i, (scope i).Nonempty) (size : ∀ i, (scope i).card ≤ K)
    (bound : ∀ c, 8 * K * Nat.card (Incidents bad scope c) ≤ Nat.card (C → Bool)) :
    ∃ u, ∀ i, u ∉ bad i := by
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite I
  let x := fun i ↦ 2 * (coins C).law.prob (bad i)
  let a : ℝ := (4 * K)⁻¹
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hp : (0 : ℝ) < K := by positivity
  have hn : (0 : ℝ) < Nat.card (C → Bool) := by exact_mod_cast Nat.card_pos
  have ha (c) : load scope x c ≤ a := by
    dsimp only [x, a]
    rw [incidence_formula]
    have hh : 8 * (K : ℝ) * Nat.card (Incidents bad scope c) ≤ Nat.card (C → Bool) :=
      by exact_mod_cast bound c
    field_simp
    linarith
  have hx (i) : 0 ≤ x i := mul_nonneg (by norm_num) ((coins C).law.nonneg _)
  have hx' (i) : x i ≤ 1/2 := by
    obtain ⟨c,hc⟩ := used i
    have hm : i ∈ testsAt scope c := by simp [testsAt,hc]
    refine (Finset.single_le_sum (f := x) (fun j _ ↦ hx j) hm).trans ((ha c).trans ?_)
    dsimp [a]
    field_simp
    linarith
  have hb (i) : (coins C).law.prob (bad i) ≤ x i * Real.exp (-2 * ((scope i).card * a)) := by
    have hsize : ((scope i).card : ℝ) ≤ K := by exact_mod_cast size i
    have small : ((scope i).card : ℝ) * a ≤ 1/4 := by
      dsimp [a]
      field_simp
      linarith
    have hhalf : 1/2 ≤ Real.exp (-2 * ((scope i).card * a)) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    calc
      _ = x i * (1/2) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (hx i)
  obtain ⟨u,hu⟩ := (coins C).law.nonempty_of_pos
    ((coins C).of_uniform_incidence dep hx hx' ha hb)
  exact ⟨u, fun i ↦ hu i (Finset.mem_univ _)⟩

end VTHam.Orbit
