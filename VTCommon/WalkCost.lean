/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Shore
import VTCommon.Kernel

/-! # Two short walks and a binary cut -/
noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace VT73.Ten.Layers
open VT73.Orientation
variable {V : Type} {S : Finset V} {f : V → ℝ}

def sel (S : Finset V) (u : V) : ℝ := if u ∈ S then 1 else 0

lemma sel_binary (S : Finset V) : Binary (sel S) := by
  intro u
  by_cases a : u ∈ S
  · exact .inr (if_pos a)
  · exact .inl (if_neg a)

lemma sel_nn (S : Finset V) (u : V) : 0 ≤ sel S u :=
  (Weight.unit_of_binary (sel_binary S) u).1

lemma sel_le (S : Finset V) (u : V) : sel S u ≤ 1 :=
  (Weight.unit_of_binary (sel_binary S) u).2

def both (S : Finset V) (x y : V) := sel S x * sel S y
def gradient (σ f : V → ℝ) (x y : V) := σ x * (f x - f y)

lemma binary_sq (bin : Binary f) (x y : V) : (f x - f y)^2 = gap f x y := by
  have vals : f x - f y = 0 ∨ f x - f y = 1 ∨ f x - f y = -1 := by
    rcases bin x with a|a <;> rcases bin y with b|b <;> norm_num [a,b]
  unfold gap
  rcases vals with h|h|h <;> norm_num [h]

variable [Fintype V] {R : Weight V} {σ : V → ℝ}

lemma sum_sel (S : Finset V) (z : V → ℝ) : ∑ x, sel S x * z x = ∑ x ∈ S, z x := by
  simp only [sel, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]

def toll (R : Weight V) (h z : V → V → ℝ) := ∑ x, ∑ y, R.w x y * h x y * z x y
def cut (R : Weight V) (h : V → V → ℝ) (f : V → ℝ) := toll R h (gap f)

lemma inside (R : Weight V) (S : Finset V) (f : V → ℝ) :
    cut R (both S) f = ∑ x ∈ S, ∑ y ∈ S, R.w x y * gap f x y := by
  have term (x y) : R.w x y * both S x y * gap f x y =
      sel S x * (sel S y * (R.w x y * gap f x y)) := by unfold both; ring
  simp only [cut,toll,term,← mul_sum, sum_sel]

lemma all_gap (R : Weight V) (bin : Binary f) :
    (∑ x, ∑ y, R.w x y * gap f x y) = 2*R.energy f := by
  simp only [Weight.energy,Weight.cross,Weight.localCost,binary_sq bin]
  ring

lemma local_gap (R : Weight V) (bin : Binary f) (x : V) :
    ∑ y, R.w x y * gap f x y = |f x - R.avg f x| := by
  have eq : f x - R.avg f x = ∑ y, R.w x y * (f x - f y) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,R.stochastic,one_mul,Weight.avg]
  rw [eq]
  have b := Weight.unit_of_binary bin
  rcases bin x with l|l
  · have neg (y) : f x - f y ≤ 0 := sub_nonpos.mpr (l.le.trans (b y).1)
    rw [abs_of_nonpos (sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (R.nn x y) (neg y)),
      ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by rw [gap,abs_of_nonpos (neg y),mul_neg]
  · have pos (y) : 0 ≤ f x - f y := sub_nonneg.mpr ((b y).2.trans l.ge)
    rw [abs_of_nonneg (sum_nonneg fun y _ => mul_nonneg (R.nn x y) (pos y))]
    exact sum_congr rfl fun y _ => by rw [gap,abs_of_nonneg (pos y)]

def spread (A : V → V → V → ℝ) (f : V → ℝ) (x y : V) :=
  ∑ a, ∑ b, A x y a * A y x b * gap f a b
def slice (R : Weight V) (S : Finset V) (x a : V) := if a ∈ S then R.w x a else 0
def localGap (R : Weight V) (S : Finset V) (f : V → ℝ) (x : V) :=
  ∑ a ∈ S, R.w x a * gap f x a

lemma spread_slice (R : Weight V) (S : Finset V) (f : V → ℝ) (x y : V) :
    spread (fun u _ => slice R S u) f x y =
      ∑ a ∈ S, ∑ b ∈ S, R.w x a*R.w y b*gap f a b := by
  unfold spread
  symm
  apply Eq.trans _ (sum_subset (subset_univ S) (fun a _ ha => by simp [slice,ha]))
  apply sum_congr rfl
  intro a ha
  apply Eq.trans _ (sum_subset (subset_univ S) (fun b _ hb => by simp [slice,hb]))
  exact sum_congr rfl fun b hb => by simp [slice,ha,hb]

/-- Expand an affine function of the two independent outer endpoints. -/
lemma separated (R : Weight V) (S : Finset V) (x y : V) (u v : V → ℝ) (c : ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, R.w x a * R.w y b * (u a + c + v b)) =
    R.mass y S * (∑ a ∈ S, R.w x a * u a) + (R.mass x S * R.mass y S) * c +
      R.mass x S * ∑ b ∈ S, R.w y b * v b := by
  have eq (a b) : R.w x a * R.w y b * (u a + c + v b) =
      (R.w x a * u a) * R.w y b + R.w x a * (R.w y b * c) + R.w x a * (R.w y b * v b) := by ring
  simp only [eq, sum_add_distrib, ← mul_sum, ← sum_mul, Weight.mass]
  ring

lemma spread_bound (R : Weight V) (S : Finset V) (f : V → ℝ) (x y : V) :
    spread (fun u _ => slice R S u) f x y ≤
      R.mass y S * localGap R S f x + (R.mass x S * R.mass y S) * gap f x y +
        R.mass x S * localGap R S f y := by
  rw [spread_slice,localGap,localGap,← separated]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (R.nn ..) (R.nn ..))
  linarith only [gap_trans f a x b, gap_trans f x y b, gap_swap f a x]

lemma Scene.expectation (R : Weight V) (u v : V → ℝ) (x y : V) :
    (∑ a, ∑ b, R.w x a * R.w y b * (u a + v b)) = R.avg u x + R.avg v y := by
  simpa [Weight.mass,R.stochastic,Weight.avg] using separated R univ x y u v 0

structure Sides (R : Weight V) (σ : V → ℝ) : Prop where
  sign : ∀ x, σ x = 1 ∨ σ x = -1
  opposite : ∀ x y, 0 < R.w x y → σ x = -σ y

lemma Sides.abs (h : Sides R σ) (x : V) : |σ x| = 1 := by
  exact abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mpr (h.sign x)

lemma Sides.reverse (h : Sides R σ) (x y : V) :
    R.w x y * σ x = -(R.w y x * σ y) := by
  rw [R.symm y x]
  rcases (R.nn x y).eq_or_lt with e|e
  · simp [←e]
  rw [h.opposite x y e,mul_neg]

lemma signed_parts (h : Sides R σ) {p : V → V → ℝ} (symm : ∀ x y, p x y = p y x)
    (f : V → ℝ) :
    toll R p (gradient σ f) = 2 * ∑ x, ∑ y, R.w x y * p x y * σ x * f x := by
  let W (a b : V) := R.w a b * p a b * σ a * f a
  have term (a b) : R.w a b * p a b * gradient σ f a b = W a b + W b a := by
    have rel := congrArg (fun r => r * (p a b * f b)) (h.reverse a b)
    unfold W gradient
    rw [symm b a]
    linarith only [rel]
  simp only [toll,term,sum_add_distrib]
  rw [sum_comm (f := fun a b => W b a), two_mul]

lemma Sides.zero (h : Sides R σ) : ∑ x, σ x = 0 := by
  have e := signed_parts h (p := fun _ _ => 1) (fun _ _ => rfl) (fun _ => 1)
  simp only [toll,gradient,sub_self,mul_zero,sum_const_zero,mul_one,← sum_mul,R.stochastic,one_mul] at e
  linarith

lemma centered_row (R : Weight V) (S : Finset V) (t : ℝ) (x : V) :
    ∑ y, R.w x y * (both S x y - t^2) = sel S x * R.mass x S - t^2 := by
  have eq (y) : R.w x y * both S x y = sel S x * (sel S y * R.w x y) := by unfold both; ring
  simp only [mul_sub,sum_sub_distrib,eq,← mul_sum,← sum_mul,R.stochastic,one_mul,sum_sel,Weight.mass]

end VT73.Ten.Layers
