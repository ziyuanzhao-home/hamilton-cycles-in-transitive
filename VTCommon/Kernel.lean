/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Basic

/-!
# Finite sums on edges and vertices

All orientations can have repeated edges. A symmetric weight uses the two
orders of a pair, with half of its mass assigned to each order.
-/

noncomputable section

namespace VT73

open Finset SimpleGraph
open scoped Classical

structure Orientation (V E : Type*) where
  tail : E → V
  head : E → V

namespace Orientation

variable {V E U : Type*} (A : Orientation V E)

def Binary (f : V → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

def grad (f : V → ℝ) (e : E) := f (A.tail e) - f (A.head e)

def project (u : V → U) : Orientation U E := ⟨u ∘ A.tail, u ∘ A.head⟩

def Connected : Prop :=
  ∀ u v, Relation.ReflTransGen (fun x y =>
    ∃ e, (A.tail e = x ∧ A.head e = y) ∨ (A.head e = x ∧ A.tail e = y)) u v

structure Shores (σ : V → ℝ) : Prop where
  sign : ∀ x, σ x = 1 ∨ σ x = -1
  plus : ∀ e, σ (A.tail e) = 1
  minus : ∀ e, σ (A.head e) = -1

def inc (e : E) (x : V) : ℝ :=
  (if A.tail e = x then 1 else 0) - (if A.head e = x then 1 else 0)

variable [Fintype E]

def div (l : E → ℝ) (x : V) := ∑ e, l e * A.inc e x

def mass (J : E → ℝ) (x : V) : ℝ :=
  ∑ e, J e * ((if A.tail e = x then 1 else 0) + (if A.head e = x then 1 else 0))

def energy (J : E → ℝ) (f : V → ℝ) := ∑ e, J e * (A.grad f e)^2

def tv {V E : Type*} [Fintype E] (A : Orientation V E) (Z : E → ℝ) (J : V → ℝ) :=
  ∑ e, Z e * |A.grad J e|

lemma div_mass {σ : V → ℝ} (sh : A.Shores σ) (l : E → ℝ) (x : V) :
    A.div l x = σ x * A.mass l x := by
  have left (e : E) : σ x * (if A.tail e = x then 1 else 0) =
      (if A.tail e = x then 1 else 0) := by
    by_cases h : A.tail e = x
    · simp [← h, sh.plus]
    · simp [h]
  have right (e : E) : σ x * (if A.head e = x then 1 else 0) =
      -(if A.head e = x then 1 else 0) := by
    by_cases h : A.head e = x
    · simp [← h, sh.minus]
    · simp [h]
  rw [div, mass, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm (σ x), mul_add, left, right, inc, sub_eq_add_neg]

theorem pair [Fintype V] (l : E → ℝ) (f : V → ℝ) :
    ∑ x, A.div l x * f x = ∑ e, l e * A.grad f e := by
  have evaluate (e : E) : ∑ x, A.inc e x * f x = A.grad f e := by
    simp [inc, grad, sub_mul, sum_sub_distrib]
  simp only [div, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, evaluate]

lemma constant_of_energy_zero {J : E → ℝ} (pos : ∀ e, 0 < J e)
    (conn : A.Connected) {f : V → ℝ} (zero : A.energy J f = 0) (x y : V) :
    f x = f y := by
  have eq (e : E) : f (A.tail e) = f (A.head e) := by
    by_contra h
    have nz : A.grad f e ≠ 0 := sub_ne_zero.mpr h
    have he : 0 < J e * (A.grad f e)^2 := mul_pos (pos e) (sq_pos_of_ne_zero nz)
    have hpos : 0 < A.energy J f :=
      sum_pos' (fun i _ => mul_nonneg (pos i).le (sq_nonneg _)) ⟨e,mem_univ _,he⟩
    exact (ne_of_gt hpos) zero
  refine Relation.ReflTransGen.trans_induction_on (motive := fun {a b} _ => f a = f b)
    (conn x y) (fun _ => rfl) ?_ (fun _ _ => Eq.trans)
  rintro a b ⟨e,h⟩
  rcases h with h|h
  · rw [← h.1,← h.2,eq]
  rw [← h.1,← h.2,eq]

end Orientation

structure Weight (V : Type*) [Fintype V] where
  w : V → V → ℝ
  nn : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x
  stochastic : ∀ x, ∑ y, w x y = 1

namespace Weight

variable {V : Type*} [Fintype V] (R : Weight V)

def mass (x : V) (S : Finset V) := ∑ y ∈ S, R.w x y

def localCost (x : V) (S : Finset V) (f : V → ℝ) (a : ℝ) :=
  ∑ y ∈ S, R.w x y * (a - f y)^2

def cross (S T : Finset V) (f : V → ℝ) := ∑ x ∈ S, R.localCost x T f (f x)

def energy (f : V → ℝ) := R.cross univ univ f / 2

def avg (f : V → ℝ) (x : V) := ∑ y, R.w x y * f y

def gap (f g : V → ℝ) := ∑ x, |f x - g x|

def UnitRange (f : V → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

lemma local_nonneg (x : V) (S : Finset V) (f : V → ℝ) (a : ℝ) :
    0 ≤ R.localCost x S f a := by
  apply sum_nonneg
  intro y _
  have := R.nn x y
  positivity

lemma energy_nonneg (f : V → ℝ) : 0 ≤ R.energy f :=
  div_nonneg (sum_nonneg fun x _ => R.local_nonneg x _ f (f x)) (by norm_num)

omit [Fintype V] in
lemma unit_of_binary {f : V → ℝ} (hf : Orientation.Binary f) : UnitRange f := by
  intro x
  rcases hf x with h | h
  · exact ⟨h.ge,h.le.trans zero_le_one⟩
  exact ⟨zero_le_one.trans h.ge,h.le⟩

lemma avg_unit {f : V → ℝ} (hf : UnitRange f) : UnitRange (R.avg f) := by
  intro x
  constructor
  · exact sum_nonneg fun y _ => mul_nonneg (R.nn x y) (hf y).1
  · exact (sum_le_sum fun y _ => mul_le_of_le_one_right (R.nn x y) (hf y).2).trans_eq
      (R.stochastic x)

lemma avg_total (f : V → ℝ) : ∑ x, R.avg f x = ∑ x, f x := by
  have left (y : V) : ∑ x, R.w x y = 1 :=
    (sum_congr rfl fun x _ => R.symm x y).trans (R.stochastic y)
  calc
    _ = ∑ y, (∑ x, R.w x y) * f y := by
      simp only [avg,sum_mul]
      exact sum_comm
    _ = _ := sum_congr rfl fun y _ => by rw [left,one_mul]

/-- Completing the square around the weighted mean in one row. -/
lemma split_cost (x : V) (f : V → ℝ) (a : ℝ) :
    R.localCost x univ f a =
      (a - R.avg f x)^2 + R.localCost x univ f (R.avg f x) := by
  have eval (c : ℝ) : R.localCost x univ f c =
      c^2 - (2*c)*R.avg f x + R.avg (fun y => f y ^ 2) x := by
    have expand (y : V) : R.w x y * (c - f y)^2 =
        R.w x y * c^2 - (2*c)*(R.w x y * f y) + R.w x y * f y^2 := by ring
    simp only [localCost, expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      R.stochastic, one_mul, avg]
  rw [eval, eval (R.avg f x)]
  ring

theorem avg_error_sq (f : V → ℝ) :
    ∑ x, (f x - R.avg f x)^2 ≤ 2*R.energy f := by
  rw [energy, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cross]
  refine sum_le_sum fun x _ => ?_
  rw [R.split_cost x f (f x)]
  exact le_add_of_nonneg_right (R.local_nonneg ..)

/-- For a cut all differences from a given vertex have the same sign. -/
theorem gap_binary {f : V → ℝ} (hf : Orientation.Binary f) :
    gap f (R.avg f) = 2 * R.energy f := by
  have sq (y : V) : f y ^ 2 = f y := by rcases hf y with h|h <;> simp [h]
  rw [energy, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), gap, cross]
  refine sum_congr rfl fun x _ => ?_
  have bounds := R.avg_unit (unit_of_binary hf) x
  rcases hf x with h|h
  · rw [h, zero_sub, abs_neg, abs_of_nonneg bounds.1]
    simp [localCost, avg, sq]
  · have rest (y : V) : R.w x y * (1 - f y)^2 = R.w x y - R.w x y * f y := by
      rcases hf y with z|z <;> simp [z]
    rw [h, abs_of_nonneg (sub_nonneg.mpr bounds.2)]
    simp only [avg, localCost, rest, sum_sub_distrib, R.stochastic]

end Weight

namespace Geometry

lemma sq_split (a b c : ℝ) :
    (a-c)^2 ≤ 2*(a-b)^2 + 2*(b-c)^2 := by
  linarith only [sq_nonneg (a-b-(b-c))]

end Geometry

namespace Metric

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R P Q : Weight V} {d : ℝ}

abbrev Arc (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}

def arcs (G : SimpleGraph V) : Orientation V (Arc G) :=
  ⟨fun e => e.1.1, fun e => e.1.2⟩

def half (G : SimpleGraph V) (R : Weight V) (e : Arc G) := R.w e.1.1 e.1.2 / 2

def OnGraph (G : SimpleGraph V) (R : Weight V) := ∀ x y, ¬G.Adj x y → R.w x y = 0

def Positive (G : SimpleGraph V) (R : Weight V) := ∀ x y, G.Adj x y → 0 < R.w x y

def Invariant (G : SimpleGraph V) (R : Weight V) :=
  ∀ (a : G ≃g G) x y, R.w (a x) (a y) = R.w x y

omit [Fintype V] in
lemma arcs_connected (h : G.Connected) : (arcs G).Connected := by
  intro x y
  refine Relation.ReflTransGen.mono (r := G.Adj) ?_ x y
    ((reachable_iff_reflTransGen x y).mp (h.preconnected x y))
  exact fun a b hab => ⟨⟨(a,b), hab⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma Positive.half_pos (p : Positive G R) (e : Arc G) : 0 < half G R e :=
  div_pos (p _ _ e.property) (by norm_num)

lemma OnGraph.energy (s : OnGraph G R) (f : V → ℝ) :
    (arcs G).energy (half G R) f = R.energy f := by
  let cost (p : V × V) := R.w p.1 p.2 * (f p.1 - f p.2)^2
  have full : ∑ e : Arc G, cost e.1 = ∑ p, cost p := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro p absent
    have off : ¬ G.Adj p.1 p.2 := fun h => absent ⟨⟨p, h⟩, rfl⟩
    simp [cost, s p.1 p.2 off]
  calc
    _ = (∑ e : Arc G, cost e.1) / 2 := by
      rw [Orientation.energy, Finset.sum_div]
      refine sum_congr rfl fun e _ => ?_
      change R.w e.1.1 e.1.2 / 2 * (f e.1.1 - f e.1.2)^2 = cost e.1 / 2
      unfold cost
      ring
    _ = _ := by rw [full, Fintype.sum_prod_type]; rfl

/-- Transport any two-variable observable through a single row of the kernel. -/
lemma Invariant.row (inv : Invariant G R) (a : G ≃g G) (F : V → V → ℝ) (x : V) :
    (∑ y, R.w x y * F (a x) (a y)) = ∑ z, R.w (a x) z * F (a x) z := by
  refine Fintype.sum_equiv a.toEquiv _ _ fun y => ?_
  change _ = R.w (a x) (a y) * F (a x) (a y)
  rw [inv a x y]

lemma Invariant.avg (inv : Invariant G Q) (a : G ≃g G) (f : V → ℝ) (x : V) :
    Q.avg (fun y => f (a y)) x = Q.avg f (a x) :=
  inv.row a (fun _ z => f z) x

lemma Invariant.energy (inv : Invariant G R) (a : G ≃g G) (f : V → ℝ) :
    R.energy (fun y => f (a y)) = R.energy f := by
  unfold Weight.energy Weight.cross
  exact congrArg (fun t : ℝ => t / 2)
    (Fintype.sum_equiv a.toEquiv _ _ (inv.row a fun x y => (f x - f y)^2))

def rowSq (Q : Weight V) (x : V) := ∑ y, (Q.w x y)^2

structure Uniform (G : SimpleGraph V) (P : Weight V) (d : ℝ) : Prop where
  pos : 0 < d
  edge : ∀ x y, G.Adj x y → P.w x y = 1/d
  supp : OnGraph G P

theorem uniform_exists {k : ℕ} (reg : Regular G k) (kp : 0 < k) :
    ∃ P, Uniform G P (k:ℝ) := by
  have hd : 0 < (k : ℝ) := by exact_mod_cast kp
  let F (x y : V) := if G.Adj x y then 1 / (k:ℝ) else 0
  have pos (x y : V) : 0 ≤ F x y := by
    unfold F
    split <;> positivity
  have symm (x y : V) : F x y = F y x := by
    unfold F
    rw [adj_comm]
  have row (x : V) : ∑ y, F x y = 1 := by
    have eq : ↑(univ.filter (G.Adj x)) = G.neighborSet x := by
      ext y
      simp
    have count : (univ.filter (G.Adj x)).card = k := by
      rw [← Set.ncard_coe_finset, eq, reg x]
    unfold F
    rw [← sum_filter, sum_const, count, nsmul_eq_mul, one_div, mul_inv_cancel₀ hd.ne']
  refine ⟨⟨F,pos,symm,row⟩, hd, fun x y e => ?_, fun x y e => ?_⟩
  · simp [F, e]
  · simp [F, e]

namespace Uniform

variable (u : Uniform G P d)

include u

lemma positive : Positive G P :=
  fun x y h => (div_pos (by norm_num : (0:ℝ)<1) u.pos).trans_eq (u.edge x y h).symm

lemma formula (x y : V) : P.w x y = if G.Adj x y then 1 / d else 0 := by
  split
  · exact u.edge x y ‹_›
  · exact u.supp x y ‹_›

lemma inv : Invariant G P := by
  intro a x y
  simp only [u.formula, a.map_adj_iff]

lemma cap (x y : V) : P.w x y ≤ 1/d := by
  rw [u.formula x y]
  split
  · exact le_rfl
  · exact (one_div_pos.mpr u.pos).le

lemma square (x : V) : rowSq P x ≤ 1/d := by
  have eq (y : V) : P.w x y ^ 2 = P.w x y * (1 / d) := by
    rw [u.formula x y]
    split <;> simp [pow_two]
  exact le_of_eq (by rw [rowSq]; simp_rw [eq]; rw [← sum_mul, P.stochastic, one_mul])

end Uniform

lemma entry_one (X : Weight V) (x y : V) : X.w x y ≤ 1 := by
  have eq := (add_sum_erase univ (X.w x) (mem_univ y)).trans (X.stochastic x)
  exact (le_add_of_nonneg_right (sum_nonneg fun z _ => X.nn x z)).trans_eq eq

variable {X : Weight V} {c : ℝ}

def mix (P X : Weight V) {c : ℝ} (cn : 0 ≤ c) (small : c ≤ 1/2) : Weight V where
  w x y := (1-c)*P.w x y + c*X.w x y
  nn x y := by
    have base : 0 ≤ 1-c := sub_nonneg.mpr (small.trans (by norm_num))
    have := P.nn x y
    have := X.nn x y
    positivity
  symm x y := congrArg₂ (fun a b => (1-c)*a+c*b) (P.symm x y) (X.symm x y)
  stochastic x := by
    have a : (∑ y, (1-c)*P.w x y) = 1-c := by rw [← mul_sum,P.stochastic,mul_one]
    have b : (∑ y, c*X.w x y) = c := by rw [← mul_sum,X.stochastic,mul_one]
    rw [sum_add_distrib,a,b,sub_add_cancel]

variable (cn : 0 ≤ c) (cs : c ≤ 1/2)

lemma mix_supp (p : OnGraph G P) (q : OnGraph G X) : OnGraph G (mix P X cn cs) := by
  intro x y off
  simp [mix, p x y off, q x y off]

lemma mix_inv (p : Invariant G P) (q : Invariant G X) : Invariant G (mix P X cn cs) := by
  intro a x y
  exact congrArg₂ (fun s t : ℝ => (1-c)*s + c*t) (p a x y) (q a x y)

lemma mix_ge (P X : Weight V) (x y : V) : P.w x y /2 ≤ (mix P X cn cs).w x y := by
  have le := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1 - c by linarith only [cs]) (P.nn x y)
  exact (show P.w x y / 2 = (1/2) * P.w x y by ring).le.trans
    (le.trans (le_add_of_nonneg_right (mul_nonneg cn (X.nn x y))))

lemma mix_avg (P X : Weight V) (f : V → ℝ) (x : V) :
    (mix P X cn cs).avg f x = (1-c)*P.avg f x+c*X.avg f x := by
  unfold Weight.avg
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change ((1-c)*P.w x y + c*X.w x y) * f y = _
  ring

lemma mix_energy (P X : Weight V) (f : V → ℝ) :
    P.energy f ≤ 2*(mix P X cn cs).energy f := by
  rw [Weight.energy, Weight.energy, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Weight.cross, Weight.localCost, sum_div]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (mix_ge cn cs P X x y) (sq_nonneg _)

end Metric
end VT73
