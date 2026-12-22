import VTHam.Join.Price

/-! # Enumerating positive-to-negative darts of the labelled graphs -/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph
open VTHam.Layers.Paper
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {σ : V → ℝ} {H : SimpleGraph V}

/-- It suffices that exactly one end has the positive label. -/
def Cross (σ : V → ℝ) (H : SimpleGraph V) : Prop :=
  ∀ ⦃x y⦄, H.Adj x y → (σ x = 1 ↔ σ y ≠ 1)

omit [Fintype V] in
lemma cross_of_opp (hs : ∀ v, σ v = 1 ∨ σ v = -1)
    (hop : ∀ ⦃x y⦄, H.Adj x y → σ x = -σ y) : Cross σ H := by
  intro x y h
  rw [hop h]
  rcases hs y with e | e <;> norm_num [e]

def valency (H : SimpleGraph V) (v : V) : ℤ := (H.neighborSet v).ncard

lemma row (H : SimpleGraph V) (x : V) :
    (∑ v, if H.Adj x v then (1 : ℤ) else 0) = valency H x := by
  have eq : univ.filter (fun v => H.Adj x v) = (H.neighborSet x).toFinset := by
    ext
    simp [mem_neighborSet]
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one, valency,
    Set.ncard_eq_toFinset_card' (H.neighborSet x)]

lemma dart_balance (h : Cross σ H) (x : V) :
    (∑ u, ∑ v, if H.Adj u v ∧ σ u = 1 then pin u x - pin v x else 0) =
      signed σ (valency H) x := by
  have left : (∑ u, ∑ v, if H.Adj u v ∧ σ u = 1 then pin u x else 0) =
      if σ x = 1 then valency H x else 0 := by
    rw [sum_eq_single x]
    · by_cases hx : σ x = 1
      · simpa [pin,hx] using row H x
      · simp [hx]
    · intro y _ hy
      simp [pin,hy]
    · simp
  have right : (∑ u, ∑ v, if H.Adj u v ∧ σ u = 1 then pin v x else 0) =
      if σ x = 1 then 0 else valency H x := by
    rw [sum_comm,sum_eq_single x]
    · have ht (y : V) : (H.Adj y x ∧ σ y = 1) ↔ (H.Adj x y ∧ σ x ≠ 1) :=
        ⟨fun a => ⟨a.1.symm,(h a.1).mp a.2⟩,fun a => ⟨a.1.symm,(h a.1.symm).mpr a.2⟩⟩
      by_cases hx : σ x = 1
      · simp [ht,hx]
      · simpa [pin,ht,hx] using row H x
    · intro y _ hy
      simp [pin,hy]
    · simp
  have eq (u v : V) : (if H.Adj u v ∧ σ u = 1 then pin u x - pin v x else 0) =
      (if H.Adj u v ∧ σ u = 1 then pin u x else 0) -
      (if H.Adj u v ∧ σ u = 1 then pin v x else 0) := by split <;> simp
  simp only [eq,sum_sub_distrib,left,right,signed]
  split <;> omega

lemma dart_price (h : Cross σ H) (F : V → ℝ) :
    (∑ u, ∑ v, if H.Adj u v ∧ σ u = 1 then |F u-F v| else 0) = price H F := by
  let f (u v : V) := if H.Adj u v ∧ σ u = 1 then |F u-F v| else 0
  have decomp (u v : V) :
      (if H.Adj u v then |F u-F v| else 0) = f u v + f v u := by
    by_cases e : H.Adj u v
    · by_cases hu : σ u = 1
      · simp [f,e,e.symm,hu,(h e).mp hu]
      · have hv := (h e.symm).mpr hu
        simp [f,e,e.symm,hv,hu,abs_sub_comm (F v) (F u)]
    · have e' : ¬H.Adj v u := fun a => e a.symm
      simp [f,e,e']
  unfold price
  simp only [decomp,sum_add_distrib]
  have he : (∑ u, ∑ v, f v u) = ∑ u, ∑ v, f u v := sum_comm
  rw [he,add_self_div_two]

def darts (σ : V → ℝ) (D : I → SimpleGraph V) : Finset (I × V × V) :=
  univ.filter fun e => (D e.1).Adj e.2.1 e.2.2 ∧ σ e.2.1 = 1

def start (red : I → Bool) (e : I × V × V) : V := if red e.1 then e.2.1 else e.2.2
def finish (red : I → Bool) (e : I × V × V) : V := if red e.1 then e.2.2 else e.2.1

def difference (D : I → SimpleGraph V) (red : I → Bool) (v : V) : ℤ :=
  ∑ i, twist (red i) (valency (D i) v)

variable {D : I → SimpleGraph V}

lemma all_balance (h : ∀ i, Cross σ (D i)) (red : I → Bool) :
    flow (darts σ D) (start red) (finish red) = signed σ (difference D red) := by
  funext v
  rw [flow,darts,sum_filter,Fintype.sum_prod_type]
  have eq (i : I) :
      (∑ e : V × V, if (D i).Adj e.1 e.2 ∧ σ e.1 = 1
        then pin (start red (i,e)) v - pin (finish red (i,e)) v else 0) =
      twist (red i) (signed σ (valency (D i)) v) := by
    rw [Fintype.sum_prod_type,← dart_balance (h i)]
    cases hi : red i
    · simp only [start,finish,hi,twist,Bool.false_eq_true,ite_false]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun w _ => by split <;> simp
    · simp [start,finish,hi,twist]
  rw [show signed σ (difference D red) v =
      ∑ i, twist (red i) (signed σ (valency (D i)) v) from ?_]
  · exact sum_congr rfl fun i _ => eq i
  · by_cases hv : σ v = 1
    · simp [signed,hv,difference]
    · simp only [signed,hv,ite_false,difference,← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases hi : red i <;> simp [twist]

lemma all_price (h : ∀ i, Cross σ (D i)) (red : I → Bool) (F : V → ℝ) :
    (∑ e ∈ darts σ D, |F (start red e)-F (finish red e)|) =
      ∑ i, price (D i) F := by
  rw [darts,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,← dart_price (h i)]
  cases hi : red i
  · simp only [start,finish,hi,Bool.false_eq_true,ite_false]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      split <;> first | rfl | exact abs_sub_comm _ _
  · simp [start,finish,hi]

end VTHam.Join.Cancel
