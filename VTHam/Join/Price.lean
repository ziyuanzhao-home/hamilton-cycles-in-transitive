import VTHam.Join.Orientation

/-!
# Cut costs of signed incidences

A red pair is directed from its positive end to its negative end. A
blue pair is directed the other way. Thus divergence at a vertex equals
its sign times the excess of red over blue incidences. In the matching
argument one needs a bound on this divergence for every cut. No order
of concatenation of the auxiliary walks enters the bound.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph
open VTHam.Layers.Paper
open scoped Classical

variable {V I K E : Type*} [Fintype V] [Fintype I] [Fintype K] [Fintype E]
    {J : K → SimpleGraph V} {m n : K → ℕ} {d e : V → ℤ}

/-- A bound valid for real test functions, in particular every cut. -/
def Paid (d : V → ℤ) (J : K → SimpleGraph V) (m : K → ℕ) : Prop :=
  ∀ F : V → ℝ, |∑ v, (d v : ℝ) * F v| ≤ ∑ j, (m j : ℝ) * price (J j) F

def signed (σ : V → ℝ) (d : V → ℤ) (v : V) : ℤ :=
  if σ v = 1 then d v else -d v

def copies (atV : E → V) (v : V) : ℤ := ∑ i, pin (atV i) v

def mass (S : Set V) (v : V) : ℤ := if v ∈ S then 1 else 0

def flow (s : Finset I) (a b : I → V) (v : V) : ℤ :=
  ∑ i ∈ s, (pin (a i) v - pin (b i) v)

lemma Paid.add (h : Paid d J m) (g : Paid e J n) :
    Paid (fun v => d v + e v) J (fun j => m j + n j) := by
  intro F
  simp only [Int.cast_add, Nat.cast_add, add_mul, sum_add_distrib]
  exact (abs_add_le ..).trans (add_le_add (h F) (g F))

lemma Paid.neg (h : Paid d J m) : Paid (fun v => -d v) J m := by
  intro F
  simpa only [Int.cast_neg,neg_mul,sum_neg_distrib,abs_neg] using h F

lemma Paid.sub (h : Paid d J m) (g : Paid e J n) :
    Paid (fun v => d v - e v) J (fun j => m j + n j) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

omit [Fintype V] [Fintype K] in
lemma signed_add (σ : V → ℝ) (d e : V → ℤ) :
    signed σ (fun v => d v + e v) = fun v => signed σ d v + signed σ e v := by
  funext v
  simp only [signed]
  split <;> omega

omit [Fintype V] [Fintype K] in
lemma signed_sub (σ : V → ℝ) (d e : V → ℤ) :
    signed σ (fun v => d v - e v) = fun v => signed σ d v - signed σ e v := by
  funext v
  simp only [signed]
  split <;> omega

omit [Fintype V] in
lemma copies_subtype (S : Set V) [Fintype S] :
    copies (fun v : S => v.val) = mass S := by
  funext v
  by_cases h : v ∈ S
  · rw [copies,sum_eq_single (⟨v,h⟩ : S)]
    · simp [pin,mass,h]
    · intro w _ hne
      simp [pin,show w.val ≠ v from fun he => hne (Subtype.ext he)]
    · simp
  · rw [copies,sum_eq_zero]
    · simp [mass,h]
    · intro w _
      simp [pin,show w.val ≠ v from fun he => h (he ▸ w.property)]

lemma pin_eval (x : V) (F : V → ℝ) : ∑ v, (pin x v : ℝ) * F v = F x := by
  simp [pin,ite_mul]

lemma copies_eval (atV : E → V) (F : V → ℝ) :
    ∑ v, (copies atV v : ℝ) * F v = ∑ i, F (atV i) := by
  simp only [copies,Int.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => pin_eval (atV i) F

omit [Fintype I] in
lemma flow_eval (s : Finset I) (a b : I → V) (F : V → ℝ) :
    ∑ v, (flow s a b v : ℝ) * F v = ∑ i ∈ s, (F (a i)-F (b i)) := by
  simp only [flow,Int.cast_sum,Int.cast_sub,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sub_mul,sum_sub_distrib,pin_eval]

/-- Interface for the outside, non-frozen copies in the layer matching
theorem. The bound permits any independent realization of the copies. -/
theorem Paid.on_copies {σ : V → ℝ} (h : Paid (signed σ d) J m)
    (hs : ∀ v, σ v = 1 ∨ σ v = -1) (atV : E → V) (hc : copies atV = d)
    (F : V → ℝ) :
    |∑ i, σ (atV i) * F (atV i)| ≤ ∑ j, (m j : ℝ) * price (J j) F := by
  have hsum := copies_eval atV (fun v => σ v * F v)
  rw [hc] at hsum
  rw [← hsum]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (h F)
  intro v _
  have hn : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hs v with hv | hv <;> simp [signed,hv,hn]

/-- A subcollection of the directed walks costs at most the original
budget. A physical edge used in several walks is counted each time. -/
theorem paid_flow {G : SimpleGraph V} (a b : I → V) (w : ∀ i, G.Walk (a i) (b i))
    (uses : ∀ u v, (∑ i, traversals (w i) u v) ≤
      ∑ j, if (J j).Adj u v then m j else 0) (s : Finset I) :
    Paid (flow s a b) J m := by
  intro F
  rw [flow_eval]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (charge a b w J m uses F))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => abs_nonneg _

end VTHam.Join.Cancel
