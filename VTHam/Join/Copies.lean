import VTHam.Join.Reserve
import VTHam.Target.Frozen

/-! # Distinct copies for the two insertion steps and the return step -/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph Target
open VTHam.Layers.Paper
open scoped Classical

variable {V E D K : Type*} [Fintype E] [Fintype D]

lemma copies_sum (a : E → V) (b : D → V) :
    copies (Sum.elim a b) = fun v => copies a v + copies b v := by
  funext v
  simp only [copies,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

lemma copies_card (a : E → V) (v : V) :
    copies a v = ({i | a i = v}.ncard : ℤ) := by
  have eq : univ.filter (fun i => a i = v) = ({i | a i = v} : Set E).toFinset := by
    ext
    simp
  rw [copies]
  simp only [pin]
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,Set.ncard_eq_toFinset_card']

def channel (U A : Set V) : U ⊕ A → V := Sum.elim Subtype.val Subtype.val

def withPairs (U A P : Set V) : (U ⊕ A) ⊕ P → V :=
  Sum.elim (channel U A) Subtype.val

variable [Fintype V] [Fintype K] {J : K → SimpleGraph V} {m : K → ℕ}
    {σ : V → ℝ} {d : V → ℤ}

lemma copies_channel (U A : Set V) :
    copies (channel U A) = load (mass U) A := by
  rw [channel,copies_sum,copies_subtype,copies_subtype]
  rfl

lemma copies_withPairs (U A P : Set V) :
    copies (withPairs U A P) = fun v => load (mass U) A v + mass P v := by
  rw [withPairs,copies_sum,copies_channel,copies_subtype]

/-- Summing on a constant test function gives the separate balance that
the signed Hall argument needs before any cut is queried. -/
lemma Paid.total {a : E → V} (h : Paid (signed σ d) J m)
    (hs : ∀ v, σ v = 1 ∨ σ v = -1) (hc : copies a = d) :
    ∑ i, σ (a i) = 0 := by
  have hh := h.on_copies hs a hc (fun _ => 1)
  simpa [price] using hh

variable [DecidableEq V] {W : Finset V} {P : SimpleGraph V} {b : V → Bool}

/-- Exactly 2-deg P copies are present at a frozen vertex. -/
def number (W : Finset V) (P : SimpleGraph V) (v : V) : ℕ :=
  if v ∈ W then 2 - P.degree v else 0

abbrev Frozen (W : Finset V) (P : SimpleGraph V) := Σ v : V, Fin (number W P v)

def frozenAt (W : Finset V) (P : SimpleGraph V) (i : Frozen W P) := i.1

lemma copies_frozen (W : Finset V) (P : SimpleGraph V) :
    copies (frozenAt W P) = fun v => (number W P v : ℤ) := by
  funext v
  rw [copies,Fintype.sum_sigma,sum_eq_single v]
  · simp only [frozenAt,pin,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  · intro x _ hx
    simp [frozenAt,pin,hx]
  · simp

lemma frozen_inside (i : Frozen W P) : frozenAt W P i ∈ W := by
  have hi := i.2.isLt
  by_contra h
  change i.1 ∉ W at h
  simp [number,h] at hi

theorem frozen_total (hb : onSide W P b true = onSide W P b false)
    (hs : ∀ v ∈ W, σ v = if b v then 1 else -1) :
    ∑ i, σ (frozenAt W P i) = 0 := by
  have h := copies_eval (frozenAt W P) σ
  rw [copies_frozen] at h
  rw [← h]
  calc
    _ = ∑ v ∈ W, (((number W P v : ℕ) : ℤ) : ℝ) * σ v := by
      symm
      refine sum_subset (subset_univ W) fun v _ hv => ?_
      simp [number,hv]
    _ = (onSide W P b true : ℝ) - (onSide W P b false : ℝ) := by
      simp only [onSide,Nat.cast_sum]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [hs v hv]
      cases he : b v <;> simp [number,hv]
    _ = 0 := by rw [hb,sub_self]

def returning (U : Set V) (W : Finset V) (P : SimpleGraph V) :
    (U × Bool) ⊕ Frozen W P → V := Sum.elim (twin U) (frozenAt W P)

lemma returning_count (U : Set V) (W : Finset V) (P : SimpleGraph V) (v : V) :
    copies (returning U W P) v = 2 * mass U v + (number W P v : ℤ) := by
  rw [returning,copies_sum,copies_twin,copies_frozen]

theorem returning_bound {U : Set V} (sep : Disjoint U (↑W : Set V)) (P : SimpleGraph V)
    (v : V) : {i | returning U W P i = v}.ncard ≤ 2 := by
  have h := returning_count U W P v
  rw [copies_card] at h
  by_cases hv : v ∈ U
  · have hw : v ∉ W := Set.disjoint_left.mp sep hv
    simp [number,mass,hv,hw] at h
    omega
  · simp [number,mass,hv] at h
    split at h <;> omega

theorem returning_total {U : Set V} (hp : Paid (signed σ (fun v => 2 * mass U v)) J m)
    (hs : ∀ v, σ v = 1 ∨ σ v = -1)
    (hb : onSide W P b true = onSide W P b false)
    (hf : ∀ v ∈ W, σ v = if b v then 1 else -1) :
    ∑ i, σ (returning U W P i) = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [returning,Sum.elim_inl,Sum.elim_inr,hp.total hs (copies_twin U),
    frozen_total hb hf, add_zero]

end VTHam.Join.Cancel
