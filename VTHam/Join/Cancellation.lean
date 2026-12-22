import VTHam.Join.Edges
import VTHam.Join.Split

/-! # Cancelling red and blue graphs under a support budget -/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph
open VTHam.Layers.Paper
open scoped Classical

variable {V I K : Type*} [Fintype V] [Fintype I] [Fintype K]
    {σ : V → ℝ} {D : I → SimpleGraph V} {J : K → SimpleGraph V} {m : K → ℕ}
    {red : I → Bool} {T : Set V} {c : V → ℤ}

/-- A graph can occur repeatedly with distinct labels and either colour. -/
def Uses (D : I → SimpleGraph V) (J : K → SimpleGraph V) (m : K → ℕ) : Prop :=
  ∀ u v, (∑ i, if (D i).Adj u v then (1 : ℕ) else 0) ≤
    ∑ j, if (J j).Adj u v then m j else 0

omit [Fintype V] in
lemma uses_uniform (cover : ∀ i, D i ≤ ⨆ j, J j) :
    Uses D J (fun _ => Fintype.card I) := by
  intro u v
  by_cases h : ∃ i, (D i).Adj u v
  · obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := iSup_adj.mp (cover i hi)
    calc
      _ ≤ ∑ _ : I, (1 : ℕ) := sum_le_sum fun _ _ => by split <;> simp
      _ = Fintype.card I := by simp
      _ ≤ _ := by
        have hsum := single_le_sum
          (f := fun k => if (J k).Adj u v then Fintype.card I else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ j)
        simpa only [ite_eq_left hj] using hsum
  · push Not at h
    simp [h]

lemma Uses.prices (uses : Uses D J m) (F : V → ℝ) :
    (∑ i, price (D i) F) ≤ ∑ j, (m j : ℝ) * price (J j) F := by
  let A (i : I) (u v : V) := if (D i).Adj u v then |F u-F v| else 0
  let B (j : K) (u v : V) := (m j : ℝ) * if (J j).Adj u v then |F u-F v| else 0
  have h (u v) : (∑ i, A i u v) ≤ ∑ j, B j u v := by
    have raw : (∑ i, if (D i).Adj u v then (1 : ℝ) else 0) ≤
        ∑ j, if (J j).Adj u v then (m j : ℝ) else 0 := by
      exact_mod_cast uses u v
    have q := mul_le_mul_of_nonneg_right raw (abs_nonneg (F u-F v))
    rw [sum_mul,sum_mul] at q
    simpa only [A,B,ite_mul,mul_ite,one_mul,zero_mul,mul_zero] using q
  have all := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun v _ => h u v
  rw [← permute A,← permute B] at all
  simp only [A,B,← mul_sum] at all
  simp only [price,← mul_div_assoc,← Finset.sum_div]
  linarith only [all]

theorem paid_darts (h : ∀ i, Cross σ (D i)) (uses : Uses D J m) (red : I → Bool)
    (t : Finset (I × V × V)) (ht : t ⊆ darts σ D) :
    Paid (flow t (start red) (finish red)) J m := by
  intro F
  rw [flow_eval]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => abs_nonneg _) ?_
  rw [all_price h]
  exact uses.prices F

/-- Without partitioning the load, a direct application of the total
signed-degree identity suffices. -/
theorem paid_difference (h : ∀ i, Cross σ (D i)) (uses : Uses D J m) (red : I → Bool) :
    Paid (signed σ (difference D red)) J m := by
  rw [← all_balance h]
  exact paid_darts h uses red _ (Finset.Subset.refl _)

/-- The two-channel version. Each part has a cut certificate supported on
a subset of the original labelled edges. No second charge arises from the
partition of the tips. -/
theorem divide (h : ∀ i, Cross σ (D i)) (uses : Uses D J m)
    (degree : difference D red = double c T) :
    ∃ A : Set V, A ⊆ T ∧ Paid (signed σ (load c A)) J m ∧
      Paid (signed σ (load c (T \ A))) J m := by
  have hn := all_balance h red
  rw [degree] at hn
  exact split_paid hn (paid_darts h uses red)

theorem paid_one {G : SimpleGraph V} (h : Cross σ G) (cover : G ≤ ⨆ j, J j) :
    Paid (signed σ (valency G)) J (fun _ => 1) := by
  have hp := paid_difference (D := fun _ : Unit => G) (fun _ => h)
    (uses_uniform (J := J) (fun _ => cover)) (fun _ => true)
  have hd : difference (fun _ : Unit => G) (fun _ => true) = valency G := by
    funext v
    simp [difference,twist]
  rw [hd] at hp
  simpa using hp

end VTHam.Join.Cancel
