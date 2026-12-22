/-
SPDX-License-Identifier: Apache-2.0
Some definitions and statement interfaces are adapted from the formalization
by Matija Bucić. See THIRD_PARTY.md for the source and the changes.
-/
import VTCommon.Cuts
import VTCommon.FiniteTools
import VTHam.Layers.Adjoin
import VTHam.Layers.Influence
import VTHam.Records.Local

section
/-! # Quadratic cost for smoothed pairs of endpoints -/
noncomputable section
open Finset Real
open scoped Classical
open VT73
open VT73.Eight.Pattern VT73.Eight.Pattern.Pairs
namespace VTHam.Layers
variable {I V : Type} [Fintype I] [Fintype V]
variable (P : Pairs I V) (R : Weight V)

def Smooth : Prop :=
  ∀ i, ∀ v, (R.avg v (P.a i) - R.avg v (P.b i))^2 ≤ P.τ * P.W.energy v

def residual (v : V → ℝ) :=
  ∑ x ∈ Nine.Cost.ends P, (v x - R.avg v x)^2

def allowance (F : V → ℝ) :=
  P.weight (P.grad F) + 32 * (P.τ * P.W.energy F + residual P R F)

lemma residual_nonneg (v : V → ℝ) : 0 ≤ residual P R v := by
  unfold residual
  positivity

lemma allowance_nonneg (v : V → ℝ) : 0 ≤ allowance P R v := by
  have hw := P.weight_nn (P.grad v)
  have he := P.W.energy_nonneg v
  have hp := P.pos
  have hr := residual_nonneg P R v
  unfold allowance
  positivity

namespace Fit
def bracket (u : I → ℝ) (v : V → ℝ) :=
  P.τ * P.W.energy v + residual P R v + size (u - P.grad v)
def cost (u : I → ℝ) (v : V → ℝ) :=
  P.weight u + 32 * bracket P R u v

lemma bracket_nonneg (u v) : 0 ≤ bracket P R u v :=
  add_nonneg (add_nonneg (mul_nonneg P.pos.le (P.W.energy_nonneg _))
    (residual_nonneg _ _ _)) (size_nn _)

lemma cost_nonneg (u v) : 0 ≤ cost P R u v :=
  add_nonneg (P.weight_nn _) (mul_nonneg (by norm_num) (bracket_nonneg _ _ _ _))

def errorLabel (x : V) : Input I V →ₗ[ℝ] ℝ :=
  label x - ∑ y, R.w x y • label y

def paired : QuadraticForm ℝ (Input I V) :=
  (∑ i, P.μ i • squared (word i)) + (32:ℝ) •
    ((P.τ/2) • (∑ x, ∑ y, P.W.w x y • squared (label x - label y)) +
      (∑ x ∈ Nine.Cost.ends P, squared (errorLabel R x)) +
      (∑ i, squared (word i - (label (P.a i) - label (P.b i)))))

lemma paired_eval (z : Input I V) : paired P R z = cost P R z.1 z.2 := by
  simp [paired,cost,bracket,weight,residual,errorLabel,Weight.avg,Weight.energy,Weight.cross,
    Weight.localCost,grad,size,squared,word,label,LinearMap.sum_apply,sq]
  <;> ring

structure Represents (Q : QuadraticForm ℝ (I → ℝ)) : Prop where
  attained : ∀ u, ∃ v, Q u = cost P R u v
  compare : ∀ u v, Q u ≤ cost P R u v

theorem minimum : ∃ Q, Represents P R Q := by
  let L : (V → ℝ) →ₗ[ℝ] Input I V := LinearMap.inr ℝ _ _
  let A : (I → ℝ) →ₗ[ℝ] Input I V := LinearMap.inl ℝ _ _
  obtain ⟨B,reach,least⟩ := eliminate_set L univ (paired P R)
    (fun z => by rw [paired_eval]; exact cost_nonneg _ _ _ _)
  refine ⟨(paired P R).comp (B.comp A), ?_, ?_⟩
  · intro u
    obtain ⟨v,hv⟩ := reach (A u)
    refine ⟨v,?_⟩
    rw [QuadraticMap.comp_apply,LinearMap.comp_apply,hv,paired_eval]
    simp [A,L]
  · intro u v
    have h := least (A u) v (by simp)
    rw [paired_eval P R (A u + L v)] at h
    simpa [QuadraticMap.comp_apply,A,L] using h

lemma coordinate (g : Smooth P R) (u v) (i : I) :
    u i ^ 2 ≤ 4 * bracket P R u v := by
  have h := size_ge (u - P.grad v) i
  rw [Pi.sub_apply, grad] at h
  unfold bracket
  by_cases e : P.a i = P.b i
  · rw [e,sub_self,sub_zero] at h
    linarith only [h, sq_nonneg (u i), mul_nonneg P.pos.le (P.W.energy_nonneg v),
      residual_nonneg P R v]
  let W : Pairs I V := { P with W := R }
  have both : (v (P.a i) - R.avg v (P.a i))^2 + (v (P.b i) - R.avg v (P.b i))^2 ≤
      residual P R v := Nine.Cost.both W v i e
  have e4 := Nine.Cost.four (u i - (v (P.a i) - v (P.b i)))
    (v (P.a i)-R.avg v (P.a i)) (R.avg v (P.a i)-R.avg v (P.b i))
    (-(v (P.b i)-R.avg v (P.b i)))
  rw [neg_sq] at e4
  linarith only [e4, h, both, g i v]

lemma bounds {Q : QuadraticForm ℝ (I → ℝ)} (rep : Represents P R Q)
    (g : Smooth P R) (u) (i : I) :
    2 * u i^2 + P.weight u ≤ Q u ∧ Q u ≤ 33 * size u := by
  constructor
  · obtain ⟨v,h⟩ := rep.attained u
    rw [h,cost]
    linarith only [coordinate P R g u v i, bracket_nonneg P R u v]
  · have h := rep.compare u 0
    have gz : P.grad 0 = 0 := by ext; simp [grad]
    simp [cost,bracket,gz,residual,Weight.avg,Weight.energy,Weight.cross,Weight.localCost] at h
    linarith only [h,P.weight_le u]
end Fit

structure Fitted (D : Model I) : Prop where
  represents : Fit.Represents P R D.Q
  strong : ∀ u i, 2 * u i^2 + P.weight u ≤ D.Q u
  scale : D.C = 33

theorem fittedModel (g : Smooth P R) (i : I) {δ K : ℝ} (dp : 0 < δ)
    (low : ∀ j, δ ≤ P.μ j) (two : 2 ≤ K) :
    ∃ D : Model I, D.root = i ∧ D.δ = δ ∧ D.K = K ∧ Fitted P R D := by
  obtain ⟨Q,hQ⟩ := Fit.minimum P R
  have h := Fit.bounds P R hQ g
  let D : Model I :=
    { Q := Q, root := i, C := 33, δ := δ, K := K
      big := by norm_num
      pos := dp
      small := (low i).trans (P.small i)
      two := two
      low := fun u j => (le_add_of_nonneg_right (P.weight_nn _)).trans (h u j).1
      bot := fun u => (P.weight_lower low u).trans
        ((le_add_of_nonneg_left (by positivity)).trans (h u i).1)
      top := fun u => (h u i).2 }
  exact ⟨D,rfl,rfl,rfl,hQ,fun u j => (h u j).1,rfl⟩

variable {P R} {D : Model I}
theorem Fitted.mass (fit : Fitted P R D) (u) : P.weight u ≤ D.Q u :=
  (le_add_of_nonneg_left (by positivity)).trans (fit.strong u D.root)

theorem Fitted.gradient (fit : Fitted P R D) (F : V → ℝ) :
    D.Q (P.grad F) ≤ allowance P R F := by
  simpa [Fit.cost,Fit.bracket,allowance,size] using fit.represents.compare (P.grad F) F

end VTHam.Layers
end
end

section
/-! # From tests on irreducible words to simultaneous cut guarantees -/
noncomputable section
open Finset Real
open scoped Classical
open VT73
open VT73.Eight.Pattern VT73.Eight.Pattern.Model
open VT73.Simplified VT73.Selection VT73.Sample
open VT73.Nine
namespace VTHam.Layers
variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {R : Weight V} {Λ e c A B : ℝ}

theorem chooseGuaranteed {price : T → ℝ} {good : (∀ t, Q t) → Prop}
    (g : Guaranteed p η price good)
    (hp : ∀ i, p i ∈ laws (Q i))
    (small : ∀ i, η i ≤ 1/2) (cap : ∀ i, price i ≤ η i) :
    ∃ x, 0 < joint p x ∧ good x := by
  obtain ⟨J,inst,U,F,dep,ne,pay,imp⟩ := g
  obtain ⟨x,hx,avoid⟩ := weighted_choices p hp F U dep ne small (fun i => (pay i).trans (cap i))
  exact ⟨x,hx,imp x avoid⟩

theorem patternsGuarantee (D : Model I) (hp : ∀ t, p t ∈ laws (Q t))
    (η : T → ℝ) (r : Rates Λ e c A B) (scale : D.C = 33)
    (floor : Λ^(-A) ≤ D.δ) (f : (∀ t, Q t) → I → ℝ → ℝ)
    (zero : ∀ x i, f x i 0 = 0)
    (uses : (I → ℝ) → Finset T) (positions : T → Finset I)
    (dep : ∀ u, Depends (uses u) (D.failure f (c*e) u))
    (touch : ∀ u ∈ D.patterns, ∀ t ∈ uses u, ∃ i ∈ positions t, u i ≠ 0)
    (penalty : ∀ u ∈ D.patterns, 2 * (∑ t ∈ uses u, η t) ≤ D.Q u)
    (tail : ∀ u ∈ D.patterns, prob p (D.failure f (c*e) u) ≤ 2 * Λ^(-(c^2*D.Q u/32))) :
    Guaranteed p η (fun t => ((positions t).card : ℝ) * Λ^(-B))
      (fun x => ∀ u, (∀ i, ternary (u i)) → tested (f x) u ≤ c*e*D.Q u) := by
  have pay (t : T) : (∑ u : D.patterns, if t ∈ uses u then prob p (D.failure f (c*e) u) *
      exp (2 * ∑ j ∈ uses u, η j) else 0) ≤ (positions t).card * Λ^(-B) := by
    refine D.trial_sum (c := c^2/2) hp η (D.failure f (c*e)) uses r.lp r.big floor r.b
      (by positivity) (by rw [scale]; exact r.budget) penalty ?_ t (positions t)
      (fun u hu => touch u hu t)
    intro u hu
    rw [show c^2/2*D.Q u/16 = c^2*D.Q u/32 by ring]
    exact tail u hu
  have h := Guaranteed.allow_empty hp η (fun t => ((positions t).card:ℝ)*Λ^(-B))
    (fun u : D.patterns => uses u) (fun u => D.failure f (c*e) u)
    (fun u => dep u) (fun u => (tail u u.property).trans_lt (r.rare (hard_two u.property))) pay
  refine h.weaken (fun _ => le_rfl) ?_
  intro x hx u tri
  exact test_of_irreducible D (f x) (zero x) (mul_pos r.cp r.ep).le
    (fun v hv => le_of_not_ge (hx ⟨v,hv⟩)) u tri

section Observations
variable {Z : Test Q I} {ψ : ℝ → ℝ} {D : Model I}

def Dominated (ψ : ℝ → ℝ) : Prop := ∀ x, ternary x → |ψ x| ≤ |x|

lemma Dominated.zero (h : Dominated ψ) : ψ 0 = 0 := by
  simpa using h 0 (Or.inr (Or.inl rfl))

lemma positivePart_dominated : Dominated (fun x => max x 0) := by
  intro x hx
  rcases hx with rfl|rfl|rfl <;> norm_num

lemma testLoad (h : Z.Inputs p η P Λ e) (form : Dominated ψ)
    {u : I → ℝ} (tri : ∀ i, ternary (u i)) (J : Finset I) (t) :
    Z.Z.load (Z.coeff ψ u J) t ≤ e^2/log Λ := by
  refine le_trans ?_ (h.load t)
  refine sum_le_sum fun i _ => ?_
  have hi : |u i| ≤ 1 := (Test.shape (ψ := id) (fun _ => rfl) (tri i)).2
  unfold Test.coeff
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((form _ (tri i)).trans hi)
  · rw [abs_zero]; exact abs_nonneg _

lemma testMass (h : Z.Inputs p η P Λ e) (hp : ∀ t, p t ∈ laws (Q t))
    (form : Dominated ψ) {u : I → ℝ} (tri : ∀ i, ternary (u i)) (J : Finset I) :
    Z.Z.mass p (Z.coeff ψ u J) ≤ P.weight u := by
  refine le_trans ?_ (h.mass_bound (ψ := id) (fun _ => rfl) tri J)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Z.Z.prob_le hp i).1
  unfold Test.coeff
  split
  · rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (form _ (tri i)) (abs_nonneg _)
  · exact le_rfl

theorem observationTail (h : Z.Inputs p η P Λ e)
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Rates Λ e c A B) (fit : Fitted P R D)
    (form : Dominated ψ) (u) (hu : u ∈ D.patterns) :
    prob p (D.failure (Z.piece p ψ) (c*e) u) ≤ 2 * Λ^(-(c^2*D.Q u/32)) := by
  let S := univ.biUnion Z.check
  have sel : ∀ x y, (∀ i ∈ S, x i = y i) → Z.sel x = Z.sel y := by
    intro x y agree
    ext j
    exact Z.knows j x y fun i hi => agree i (mem_biUnion.mpr ⟨j, mem_univ j,hi⟩)
  have sep : ∀ j i, i ∈ Z.Z.use j → i ∉ S := by
    intro j i hi hs
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hs
    exact disjoint_left.mp (Z.separate j k) hi hk
  have tri := ((D.member u).mp hu).1
  have le := sublist Z.Z hp S Z.sel (Z.coeff ψ u) sel sep r.lp (zero_lt_one.trans_le r.big)
    r.ep r.cp r.small (hard_two hu) (testLoad h form tri)
    (fun J => (testMass h hp form tri J).trans (fit.mass u))
  simp only [Test.err] at le
  exact le
def Cut (Z : Test Q I) (p : (t : T) → Q t → ℝ) (P : Pairs I V)
    (R : Weight V) (ψ : ℝ → ℝ) (α : ℝ) (x : ∀ t, Q t) : Prop :=
  ∀ F, Orientation.Binary F → |Z.deviation p P ψ x F| ≤ α * allowance P R F

theorem cutGuarantee (h : Z.Inputs p η P Λ e) (hp : ∀ t, p t ∈ laws (Q t))
    (r : Rates Λ e c A B) (g : Smooth P R) (low : ∀ i, Λ^(-A) ≤ P.μ i)
    (form : Dominated ψ) :
    Guaranteed p η (Z.price Λ B) (Cut Z p P R ψ (c*e)) := by
  have nn := (mul_pos r.cp r.ep).le
  rcases isEmpty_or_nonempty I with empty | non
  · refine ⟨Empty, inferInstance, fun _ => ∅, fun _ _ => False, fun b => b.elim, fun b => b.elim,
      ?_, ?_⟩
    · intro t
      have lp := r.lp
      rw [sum_of_isEmpty]
      unfold Test.price
      positivity
    · intro x _ F _
      rw [Test.deviation_eq, tested, sum_of_isEmpty, abs_zero]
      exact mul_nonneg nn (allowance_nonneg _ _ _)
  obtain ⟨i⟩ := non
  obtain ⟨D,_,floor,_,fit⟩ := fittedModel P R g i (rpow_pos_of_pos r.lp (-A)) low
    (le_refl (2:ℝ))
  have h' := patternsGuarantee D hp η r fit.scale floor.ge (Z.piece p ψ)
    (fun x j => by simp [Test.piece,form.zero]) Z.used Z.positions
    (Z.reads p form.zero D (c*e)) (fun _ _ _ ht => Z.touch ht)
    (fun u hu => (h.penalty ((D.member u).mp hu).1).trans (fit.mass u))
    (observationTail h hp r fit form)
  refine h'.weaken (fun _ => le_rfl) ?_
  intro x hx F binary
  rw [Test.deviation_eq]
  exact (hx (P.grad F) (Test.ternary_grad P binary)).trans
    (mul_le_mul_of_nonneg_left (fit.gradient F) nn)

theorem signedAndAbsolute (h : Z.Inputs p η P Λ e) (hp : ∀ t, p t ∈ laws (Q t))
    (r : Rates Λ e c A B) (g : Smooth P R) (low : ∀ i, Λ^(-A) ≤ P.μ i) :
    Guaranteed p η (fun t => 2 * Z.price Λ B t)
      (fun x => Cut Z p P R id (c*e) x ∧ Cut Z p P R abs (c*e) x) := by
  have a := cutGuarantee h hp r g low (ψ := id) (fun _ _ => le_rfl)
  have b := cutGuarantee h hp r g low (ψ := abs) (fun _ _ => (abs_abs _).le)
  simpa only [two_mul] using a.combine b

end Observations
end VTHam.Layers
end
end

section
/-!
# A3. Elementary energy identities and the two-point probe
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73
open VT73.Metric

namespace VTHam.Layers

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R W : Weight V} {d : ℝ}

theorem sum_left (W : Weight V) (g : V → ℝ) :
    (∑ x, ∑ y, W.w x y * g x) = ∑ x, g x := by
  exact sum_congr rfl (fun x _ => by rw [← sum_mul, W.stochastic, one_mul])

theorem sum_right (W : Weight V) (g : V → ℝ) :
    (∑ x, ∑ y, W.w x y * g y) = ∑ y, g y := W.avg_total g

theorem energy_pairing (W : Weight V) (f : V → ℝ) :
    W.energy f = (∑ x, (f x)^2) - ∑ x, f x * W.avg f x := by
  let g (x : V) := (f x)^2
  have eq : W.cross univ univ f =
      ((∑ x, ∑ y, W.w x y * g x) + (∑ x, ∑ y, W.w x y * g y)) -
        2 * (∑ x, f x * W.avg f x) := by
    simp only [Weight.cross, Weight.localCost, Weight.avg, Finset.mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold g; ring
  rw [Weight.energy, eq, sum_left, sum_right]
  unfold g
  ring

theorem energy_max (W : Weight V) (f : V → ℝ) :
    W.energy f ≤ 2 * ∑ x, (f x)^2 := by
  let g (x : V) := (f x)^2
  have le : W.cross univ univ f ≤
      2 * (∑ x, ∑ y, W.w x y * g x) + 2 * (∑ x, ∑ y, W.w x y * g y) := by
    simp only [Weight.cross, Weight.localCost, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have k := mul_nonneg (W.nn x y) (sq_nonneg (f x + f y))
    unfold g
    linarith only [k]
  rw [sum_left, sum_right] at le
  unfold g at le
  unfold Weight.energy
  linarith only [le]

theorem energy_subadd (W : Weight V) (f g : V → ℝ) :
    W.energy f ≤ 2 * W.energy g + 2 * W.energy (f-g) := by
  have le : W.cross univ univ f ≤
      2 * W.cross univ univ g + 2 * W.cross univ univ (f-g) := by
    simp only [Weight.cross, Weight.localCost, Finset.mul_sum, ← sum_add_distrib,
      Pi.sub_apply]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    linarith only [mul_nonneg (W.nn x y) (sq_nonneg (f x - f y - 2*(g x - g y)))]
  unfold Weight.energy
  linarith only [le]

theorem energy_mix (R W : Weight V) {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2)
    (f : V → ℝ) :
    (Metric.mix R W tn ts).energy f = (1-t) * R.energy f + t * W.energy f := by
  rw [energy_pairing, energy_pairing, energy_pairing]
  have commute (x : V) (a b : ℝ) : f x * (a * b) = a * (f x * b) := mul_left_comm _ _ _
  simp only [Metric.mix_avg, mul_add, commute,
    sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The denominator used when selecting the invariant walk W. -/
def jointEnergy (R W : Weight V) (f : V → ℝ) :=
  R.energy f + W.energy (R.avg f)

lemma jointEnergy_nonneg (R W : Weight V) (f : V → ℝ) :
    0 ≤ jointEnergy R W f := add_nonneg (R.energy_nonneg _) (W.energy_nonneg _)

lemma jointEnergy_mix (R W X : Weight V) {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2)
    (f : V → ℝ) :
    jointEnergy R (Metric.mix W X tn ts) f =
      (1-t) * jointEnergy R W f + t * jointEnergy R X f := by
  unfold jointEnergy
  rw [energy_mix]
  ring

theorem comparison (R W : Weight V) {μ : ℝ} (mn : 0 ≤ μ) (ms : μ ≤ 1/2) (f : V → ℝ) :
    μ * jointEnergy R W f ≤ 9 * (Metric.mix R W mn ms).energy f := by
  have err : W.energy (R.avg f - f) ≤ 4 * R.energy f := by
    have le := energy_max W (R.avg f - f)
    have flip (x) : (R.avg f x - f x)^2 = (f x - R.avg f x)^2 := sub_sq_comm _ _
    simp only [Pi.sub_apply, flip] at le
    linarith only [le, R.avg_error_sq f]
  have l : W.energy (R.avg f) ≤ 2*W.energy f + 8*R.energy f := by
    linarith only [energy_subadd W (R.avg f) f, err]
  rw [energy_mix]
  unfold jointEnergy
  linarith only [mul_le_mul_of_nonneg_left l mn,
    mul_nonneg (sub_nonneg.mpr ms) (R.energy_nonneg f), mul_nonneg mn (W.energy_nonneg f)]

namespace Probe

def delta (x y : V) : V → ℝ :=
  fun z => (if z = x then 1 else 0) - (if z = y then 1 else 0)

lemma avg (R : Weight V) (x y v : V) :
    R.avg (delta x y) v = R.w v x - R.w v y := by
  simp [Weight.avg, delta, mul_sub, sum_sub_distrib]

lemma norm {x y : V} (ne : x ≠ y) :
    ∑ v, (delta x y v)^2 = 2 := by
  have eq (v) : (delta x y v)^2 =
      (if v = x then (1:ℝ) else 0) + (if v = y then 1 else 0) := by
    by_cases hx : v = x
    · simp [hx, delta, ne]
    · by_cases hy : v = y <;> simp [hx, hy, delta, ne.symm]
  simp only [eq, sum_add_distrib]
  simp
  <;> norm_num

lemma energy (u : Uniform G R d) {x y : V} (adj : G.Adj x y) :
    R.energy (delta x y) = 2 + 2/d := by
  have eq (g : V → ℝ) : ∑ v, delta x y v * g v = g x - g y := by
    simp [delta, sub_mul, sum_sub_distrib]
  rw [energy_pairing, norm adj.ne, eq, avg, avg, u.edge x y adj, u.edge y x adj.symm,
    u.supp x x (G.loopless.irrefl x), u.supp y y (G.loopless.irrefl y)]
  ring

lemma smoothNorm (u : Uniform G R d) (x y : V) :
    ∑ v, (R.avg (delta x y) v)^2 ≤ 2/d := by
  have le : ∑ v, (R.avg (delta x y) v)^2 ≤ Metric.rowSq R x + Metric.rowSq R y := by
    rw [Metric.rowSq, Metric.rowSq, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [avg, R.symm v x, R.symm v y]
    linarith only [mul_nonneg (R.nn x v) (R.nn y v)]
  exact le.trans ((add_le_add (u.square x) (u.square y)).trans_eq (by ring))

lemma bound (u : Uniform G R d) (W : Weight V) {x y : V} (adj : G.Adj x y) :
    jointEnergy R W (delta x y) ≤ 2 + 6/d := by
  rw [jointEnergy, energy u adj]
  refine (add_le_add le_rfl ((energy_max W (R.avg (delta x y))).trans
    (mul_le_mul_of_nonneg_left (smoothNorm u x y) (by norm_num)))).trans_eq ?_
  ring

end Probe
end VTHam.Layers
end

/-!
# A3. The least factor on an edge

The infimum is over an explicit nonempty set of real constants, even on
nonedges. Its defining inequality is preserved without any division by a
zero energy.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Metric

namespace VTHam.Layers

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R W : Weight V} {d : ℝ}

def Factors (G : SimpleGraph V) (R W : Weight V) (x y : V) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ f, G.Adj x y →
    (R.avg f x - R.avg f y)^2 ≤ c * jointEnergy R W f}

def slope (G : SimpleGraph V) (R W : Weight V) (x y : V) :=
  sInf (Factors G R W x y)

def edgeCap (d : ℝ) := 12 + 8*d

lemma edgeCap_pos (dp : 0 < d) : 0 < edgeCap d := by unfold edgeCap; positivity

lemma raw_difference (u : Uniform G R d) {x y : V} (e : G.Adj x y) (f : V → ℝ) :
    (f x - f y)^2 ≤ 2*d*R.energy f := by
  have a : R.w x y * (f x - f y)^2 ≤ R.localCost x univ f (f x) :=
    single_le_sum (f := fun z => R.w x z * (f x - f z)^2)
      (fun z _ => mul_nonneg (R.nn _ _) (sq_nonneg _)) (mem_univ y)
  have b : R.localCost x univ f (f x) ≤ R.cross univ univ f :=
    single_le_sum (f := fun z => R.localCost z univ f (f z))
      (fun z _ => R.local_nonneg ..) (mem_univ x)
  have c := a.trans b
  rw [u.edge _ _ e, one_div, ← div_eq_inv_mul, div_le_iff₀ u.pos] at c
  unfold Weight.energy
  linarith only [c]

lemma cap_factor (u : Uniform G R d) (W : Weight V) (x y : V) :
    edgeCap d ∈ Factors G R W x y := by
  refine ⟨(edgeCap_pos u.pos).le, ?_⟩
  intro f e
  have b (v : V) : (f v - R.avg f v)^2 ≤ 2 * R.energy f :=
    (single_le_sum (f := fun z => (f z - R.avg f z)^2)
      (fun z _ => sq_nonneg _) (mem_univ v)).trans (R.avg_error_sq f)
  have s := Geometry.sq_split (R.avg f x) (f x) (R.avg f y)
  have t := Geometry.sq_split (f x) (f y) (R.avg f y)
  have e1 : (R.avg f x - R.avg f y)^2 ≤ edgeCap d * R.energy f := by
    unfold edgeCap
    linarith only [s, t, raw_difference u e f, b x, b y]
  exact e1.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (W.energy_nonneg _)) (edgeCap_pos u.pos).le)

theorem slope_min {x y : V} {c : ℝ} (h : c ∈ Factors G R W x y) :
    slope G R W x y ≤ c :=
  csInf_le (show BddBelow (Factors G R W x y) from ⟨0, fun _ h => h.1⟩) h

theorem slope_spec (u : Uniform G R d) (W : Weight V) (x y : V) :
    slope G R W x y ∈ Factors G R W x y := by
  have hn : (Factors G R W x y).Nonempty := ⟨_,cap_factor u W x y⟩
  have pos : 0 ≤ slope G R W x y := le_csInf hn (fun c h => h.1)
  refine ⟨pos, ?_⟩
  intro f e
  rcases (jointEnergy_nonneg R W f).eq_or_lt with z|p
  · have b := (cap_factor u W x y).2 f e
    rw [← z, mul_zero] at b ⊢
    exact b
  · apply (div_le_iff₀ p).mp
    exact le_csInf hn fun c h => (div_le_iff₀ p).mpr (h.2 f e)

theorem slope_bound (u : Uniform G R d) (W : Weight V) (x y : V) :
    0 ≤ slope G R W x y ∧ slope G R W x y ≤ edgeCap d :=
  ⟨(slope_spec u W x y).1, slope_min (cap_factor u W x y)⟩

theorem slope_off (u : Uniform G R d) (W : Weight V) {x y : V} (no : ¬ G.Adj x y) :
    slope G R W x y = 0 :=
  le_antisymm (slope_min ⟨le_rfl, fun _ e => (no e).elim⟩) (slope_spec u W x y).1

lemma slope_flip (u : Uniform G R d) (W : Weight V) (x y : V) :
    slope G R W x y ≤ slope G R W y x := by
  have h := slope_spec u W y x
  refine slope_min ⟨h.1, ?_⟩
  intro f e
  rw [sub_sq_comm]
  exact h.2 f e.symm

theorem slope_symm (u : Uniform G R d) (W : Weight V) (x y : V) :
    slope G R W x y = slope G R W y x :=
  le_antisymm (slope_flip u W x y) (slope_flip u W y x)

lemma slope_move (u : Uniform G R d) (inv : Invariant G W) (a : G ≃g G) (x y : V) :
    slope G R W (a x) (a y) ≤ slope G R W x y := by
  have h := slope_spec u W x y
  refine slope_min ⟨h.1, ?_⟩
  intro f e
  have z := h.2 (fun v => f (a v)) (a.map_adj_iff.mp e)
  have avg : R.avg (fun v => f (a v)) = fun v => R.avg f (a v) :=
    funext (u.inv.avg a f)
  rw [jointEnergy, u.inv.energy a f, avg, inv.energy a (R.avg f)] at z
  exact z

theorem slope_invariant (u : Uniform G R d) (inv : Invariant G W)
    (a : G ≃g G) (x y : V) : slope G R W (a x) (a y) = slope G R W x y := by
  refine le_antisymm (slope_move u inv a x y) ?_
  simpa using slope_move u inv a.symm (a x) (a y)

end VTHam.Layers
end

/-!
# A3. The weighted average of the optimal factors

Both copies of an undirected edge are retained, each with half weight.
The first block of rows is tested on a signed pair of point masses.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Metric

namespace VTHam.Layers

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R W : Weight V} {d : ℝ}

namespace Trace

abbrev Index (V : Type) := (V × V) ⊕ (V × V)

def average (R : Weight V) (x : V) : Influence.Row V :=
  ∑ y, R.w x y • LinearMap.proj y

lemma average_apply (R : Weight V) (x : V) (f : V → ℝ) :
    average R x f = R.avg f x := by
  simp [average, Weight.avg, LinearMap.sum_apply]

def rows (R W : Weight V) : Index V → Influence.Row V
  | .inl (x,y) => √(R.w x y / 2) • ((LinearMap.proj x : Influence.Row V) - (LinearMap.proj y : Influence.Row V))
  | .inr (x,y) => √(W.w x y / 2) • (average R x - average R y)

def factors (G : SimpleGraph V) (R W : Weight V) (d : ℝ) : Index V → ℝ
  | .inl (x,y) => R.w x y * (d / (d+3))
  | .inr (x,y) => (W.w x y / 2) * slope G R W x y

lemma left (R W : Weight V) (x y : V) (f : V → ℝ) :
    (rows R W (.inl (x,y)) f)^2 = R.w x y / 2 * (f x-f y)^2 := by
  simp only [rows, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply,
    LinearMap.proj_apply, mul_pow, Real.sq_sqrt (div_nonneg (R.nn x y) (by norm_num : (0:ℝ) ≤ 2))]

lemma right (R W : Weight V) (x y : V) (f : V → ℝ) :
    (rows R W (.inr (x,y)) f)^2 = W.w x y / 2 * (R.avg f x - R.avg f y)^2 := by
  simp only [rows, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply,
    average_apply, mul_pow, Real.sq_sqrt (div_nonneg (W.nn x y) (by norm_num : (0:ℝ) ≤ 2))]

lemma mass (R W : Weight V) (f : V → ℝ) :
    Influence.mass (rows R W) f = jointEnergy R W f := by
  unfold Influence.mass jointEnergy Weight.energy Weight.cross Weight.localCost
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [left, right, div_mul_eq_mul_div, ← Finset.sum_div]

lemma lowerLeft (u : Uniform G R d) {x y : V} {c : ℝ} (cn : 0 ≤ c)
    (b : ∀ f, (rows R W (.inl (x,y)) f)^2 ≤ c * Influence.mass (rows R W) f) :
    R.w x y * (d / (d+3)) ≤ c := by
  by_cases adj : G.Adj x y
  · have h := b (Probe.delta x y)
    rw [left, mass] at h
    have eq : Probe.delta x y x - Probe.delta x y y = 2 := by
      norm_num [Probe.delta, adj.ne, adj.ne.symm]
    rw [eq] at h
    have le := h.trans (mul_le_mul_of_nonneg_left (Probe.bound u W adj) cn)
    have dp := u.pos
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have mult := mul_le_mul_of_nonneg_right le dp.le
    have q : 6 / d * d = (6:ℝ) := div_mul_cancel₀ _ dp.ne'
    linarith only [mult, congrArg (c * ·) q]
  · rw [u.supp _ _ adj, zero_mul]
    exact cn

lemma lowerRight {x y : V} {c : ℝ} (cn : 0 ≤ c)
    (b : ∀ f, (rows R W (.inr (x,y)) f)^2 ≤ c * Influence.mass (rows R W) f) :
    W.w x y / 2 * slope G R W x y ≤ c := by
  rcases (div_nonneg (W.nn x y) (by norm_num : (0:ℝ) ≤ 2)).eq_or_lt with z|p
  · rw [← z, zero_mul]
    exact cn
  · rw [mul_comm, ← le_div_iff₀ p]
    refine slope_min ⟨div_nonneg cn p.le, ?_⟩
    intro f _
    have h := b f
    rw [right, mass, mul_comm (W.w x y / 2)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    exact h

end Trace

theorem weightedSlope (u : Uniform G R d) (W : Weight V) :
    (∑ x, ∑ y, W.w x y * slope G R W x y) ≤
      (Fintype.card V : ℝ) * (6 / (d+3)) := by
  have bound := Influence.sum_le (Trace.rows R W) (Trace.factors G R W d)
    (by
      rintro (⟨x,y⟩|⟨x,y⟩) c cn h
      · exact Trace.lowerLeft u cn h
      · exact Trace.lowerRight cn h)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at bound
  have a : (∑ x, ∑ y, R.w x y * (d/(d+3))) =
      (Fintype.card V : ℝ) * (d/(d+3)) := by
    simp only [← sum_mul, R.stochastic, sum_const, card_univ, nsmul_eq_mul, one_mul]
  simp only [Trace.factors] at bound
  rw [a] at bound
  have dp := u.pos
  have eq : d/(d+3) + (6/(d+3))/2 = 1 := by field_simp; ring
  have same : (∑ x, ∑ y, W.w x y / 2 * slope G R W x y) =
      (∑ x, ∑ y, W.w x y * slope G R W x y)/2 := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [same] at bound
  linarith only [bound, congrArg ((Fintype.card V : ℝ) * ·) eq]

end VTHam.Layers
end

/-!
# A3. Choosing the middle step

A uniform upper bound for all the slopes is obtained by a single-step
descent argument at an approximate minimizer of the sum of squared excesses.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Metric

namespace VTHam.Layers

/-- Approximate minimization is enough. This lemma uses no compactness
or differentiability of the family being optimized. -/
theorem arbitrarilySmall {S : Set ℝ} (ne : S.Nonempty) (nn : ∀ x ∈ S, 0 ≤ x)
    {K : ℝ} (kn : 0 ≤ K)
    (step : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      ∃ y ∈ S, y ≤ (1-t) * x + t^2*K)
    {δ : ℝ} (dp : 0 < δ) : ∃ x ∈ S, x < δ := by
  let t := min (1/2) (δ / (2*(K+1)))
  have tp : 0 < t := lt_min (by norm_num) (by positivity)
  have ts : t ≤ 1/2 := min_le_left _ _
  have budget : t * (2*(K+1)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have lower : BddBelow S := ⟨0, fun _ h => nn _ h⟩
  obtain ⟨x,mx,hx⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + t*δ/2 from lt_add_of_pos_right _ (by positivity))
  obtain ⟨y,my,hy⟩ := step _ mx t tp ts
  refine ⟨x,mx,?_⟩
  apply (mul_lt_mul_iff_right₀ tp).mp
  linarith only [hx, hy, csInf_le lower my,
    mul_le_mul_of_nonneg_left budget tp.le, sq_nonneg t]

private lemma product_mix {q a b x y t : ℝ}
    (qn : 0 ≤ q) (an : 0 ≤ a) (bn : 0 ≤ b) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (p : q ≤ a*x) (r : q ≤ b*y) (tn : 0 ≤ t) (ts : t ≤ 1/2) :
    q ≤ ((1-t)*a+t*b) * ((1-t)*x+t*y) := by
  have cross : 2*q ≤ a*y+b*x := by
    by_contra! bad
    have sq := mul_self_lt_mul_self
      (add_nonneg (mul_nonneg an yn) (mul_nonneg bn xn)) bad
    have prod := mul_le_mul p r qn (mul_nonneg an xn)
    linarith only [sq, prod, sq_nonneg (a*y-b*x)]
  have pay := mul_nonneg (show 0 ≤ 1-t by linarith) tn
  linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left r (sq_nonneg t), mul_le_mul_of_nonneg_left cross pay]

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R W : Weight V} {d : ℝ}

theorem convexSlope (u : Uniform G R d) (W X : Weight V)
    {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2) (x y : V) :
    slope G R (Metric.mix W X tn ts) x y ≤
      (1-t) * slope G R W x y + t * slope G R X x y := by
  have h := slope_spec u W x y
  have k := slope_spec u X x y
  refine slope_min ⟨add_nonneg (mul_nonneg (by linarith) h.1) (mul_nonneg tn k.1), ?_⟩
  intro f e
  rw [jointEnergy_mix]
  exact product_mix (sq_nonneg _) h.1 k.1 (jointEnergy_nonneg R W f)
    (jointEnergy_nonneg R X f) (h.2 f e) (k.2 f e) tn ts

namespace Descent

def baseline (d : ℝ) := 6/(d+3)

def score (G : SimpleGraph V) (R : Weight V) (d : ℝ) (W : Weight V) (x y : V) :=
  max 0 (slope G R W x y - baseline d)

def potential (G : SimpleGraph V) (R : Weight V) (d : ℝ) (W : Weight V) :=
  ∑ x, ∑ y, (score G R d W x y)^2

lemma score_nonneg (G : SimpleGraph V) (R : Weight V) (d : ℝ) (W : Weight V) (x y : V) :
    0 ≤ score G R d W x y := le_max_left _ _

lemma potential_nonneg (G : SimpleGraph V) (R : Weight V) (d : ℝ) (W : Weight V) :
    0 ≤ potential G R d W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma scope (u : Uniform G R d) (inv : Invariant G W) (a : G ≃g G) (x y : V) :
    score G R d W (a x) (a y) = score G R d W x y := by
  unfold score
  rw [slope_invariant u inv a]

lemma response (u : Uniform G R d) (tr : VertexTransitive G) [Nonempty V]
    (inv : Invariant G W) :
    ∃ X : Weight V, OnGraph G X ∧ Invariant G X ∧
      (∑ x, ∑ y, score G R d W x y * (slope G R X x y - baseline d)) ≤ 0 := by
  obtain ⟨o⟩ := ‹Nonempty V›
  let s := score G R d W
  let m := ∑ y, s o y
  have same (x : V) : ∑ y, s x y = m := by
    obtain ⟨a,ax⟩ := tr x o
    exact Fintype.sum_equiv a.toEquiv _ _ fun y => by
      change s x y = s o (a y)
      rw [← ax]
      exact (scope u inv a x y).symm
  have nn (x y : V) : 0 ≤ s x y := score_nonneg .. 
  have mn : 0 ≤ m := sum_nonneg (fun _ _ => nn _ _)
  rcases mn.eq_or_lt with z|mp
  · have zero (x y : V) : s x y = 0 := by
      have sm := single_le_sum (s := univ) (f := s x) (fun _ _ => nn _ _) (mem_univ y)
      exact le_antisymm (sm.trans_eq ((same x).trans z.symm)) (nn _ _)
    refine ⟨R,u.supp,u.inv,?_⟩
    change (∑ x, ∑ y, s x y * (slope G R R x y - baseline d)) ≤ 0
    simp [zero]
  let X : Weight V := {
    w := fun x y => s x y / m
    nn := fun x y => div_nonneg (nn x y) mp.le
    symm := by
      intro x y
      unfold s score
      rw [slope_symm u W x y]
    stochastic := by
      intro x
      rw [← sum_div, same x, div_self mp.ne'] }
  refine ⟨X, ?_, ?_, ?_⟩
  · intro x y no
    have dp := u.pos
    have bn : 0 ≤ baseline d := by unfold baseline; positivity
    simp [X,s,score,slope_off u W no, max_eq_left (neg_nonpos.mpr bn)]
  · intro a x y
    change s (a x) (a y) / m = s x y / m
    rw [show s (a x) (a y) = s x y from scope u inv a x y]
  · have raw : (∑ x, ∑ y, X.w x y * (slope G R X x y - baseline d)) ≤ 0 := by
      have line (x) : ∑ y, X.w x y * baseline d = baseline d := by
        rw [← sum_mul, X.stochastic, one_mul]
      simp only [mul_sub, sum_sub_distrib, line, sum_const, card_univ, nsmul_eq_mul]
      exact sub_nonpos.mpr (weightedSlope u X)
    have eq (x y : V) : m * (X.w x y * (slope G R X x y - baseline d)) =
        score G R d W x y * (slope G R X x y - baseline d) := by
      rw [← mul_assoc]
      congr 1
      change m * (s x y / m) = s x y
      field_simp
    have h := mul_nonpos_of_nonneg_of_nonpos mp.le raw
    simp only [Finset.mul_sum, eq] at h
    exact h

lemma progress (u : Uniform G R d) (W X : Weight V)
    (pay : (∑ x, ∑ y, score G R d W x y * (slope G R X x y - baseline d)) ≤ 0)
    {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2) :
    potential G R d (Metric.mix W X tn ts) ≤
      (1-t) * potential G R d W +
      t^2 * (∑ _x : V, ∑ _y : V, (edgeCap d + baseline d)^2) := by
  let a := score G R d W
  let b (x y : V) := slope G R X x y - baseline d
  have ct : 0 ≤ 1-t := by linarith
  have bound (x y : V) : (score G R d (Metric.mix W X tn ts) x y)^2 ≤
      (1-t)*(a x y)^2 + (2*(1-t)*t)*(a x y * b x y) +
        t^2*(edgeCap d + baseline d)^2 := by
    let z := (1-t)*a x y + t*b x y
    have old : slope G R W x y - baseline d ≤ a x y := le_max_right _ _
    have le : slope G R (Metric.mix W X tn ts) x y - baseline d ≤ z := by
      unfold z b
      linarith only [convexSlope u W X tn ts x y, mul_le_mul_of_nonneg_left old ct]
    have sq : (score G R d (Metric.mix W X tn ts) x y)^2 ≤ z^2 := by
      unfold score
      rcases le_total (slope G R (Metric.mix W X tn ts) x y - baseline d) 0 with h|h
      · rw [max_eq_left h, zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_right h]
        exact pow_le_pow_left₀ h le 2
    have bnd : (b x y)^2 ≤ (edgeCap d + baseline d)^2 := by
      have dp := u.pos
      have bn : 0 ≤ baseline d := by unfold baseline; positivity
      have sl := slope_bound u X x y
      have ab : |b x y| ≤ edgeCap d + baseline d := by
        unfold b
        rw [abs_le]
        constructor <;> linarith only [sl.1, sl.2, bn]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ab 2
    unfold z at sq
    linarith only [sq, mul_le_mul_of_nonneg_left bnd (sq_nonneg t),
      mul_nonneg (mul_nonneg tn ct) (sq_nonneg (a x y))]
  have total := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => bound x y))
  simp only [sum_add_distrib, ← Finset.mul_sum] at total
  have cross := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*(1-t)*t by positivity) pay
  exact total.trans (add_le_add (add_le_of_nonpos_right cross) le_rfl)

end Descent
end VTHam.Layers
end

/-!
# A3. A single invariant kernel controlling all the edges

The averaging operator is the original uniform walk. Only the energy
uses the modified kernel. The constants are independent of the size of
the graph and the mixing parameter can be fixed before the degree.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Metric

namespace VTHam.Layers
open Descent

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R W P : Weight V} {d μ : ℝ}

theorem chooseMiddle [Nonempty V] (u : Uniform G R d) (tr : VertexTransitive G) :
    ∃ W : Weight V, OnGraph G W ∧ Invariant G W ∧
      ∀ x y, G.Adj x y → ∀ f,
        (R.avg f x - R.avg f y)^2 ≤ (6/d) * jointEnergy R W f := by
  let S := {r : ℝ | ∃ W : Weight V, OnGraph G W ∧ Invariant G W ∧ r = potential G R d W}
  let K := ∑ _x : V, ∑ _y : V, (edgeCap d + baseline d)^2
  have kn : 0 ≤ K := sum_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have ne : S.Nonempty := ⟨_, R, u.supp, u.inv, rfl⟩
  have nn (z) (hz : z ∈ S) : 0 ≤ z := by
    obtain ⟨X,_,_,rfl⟩ := hz
    exact potential_nonneg .. 
  have step (z) (hz : z ∈ S) (t : ℝ) (tp : 0 < t) (ts : t ≤ 1/2) :
      ∃ r ∈ S, r ≤ (1-t)*z+t^2*K := by
    obtain ⟨W,supp,inv,rfl⟩ := hz
    obtain ⟨X,xs,xi,pay⟩ := response u tr inv
    exact ⟨_,⟨Metric.mix W X tp.le ts, Metric.mix_supp tp.le ts supp xs,
      Metric.mix_inv tp.le ts inv xi, rfl⟩,progress u W X pay tp.le ts⟩
  have diff : 0 < 6/d - baseline d := by
    unfold baseline
    exact sub_pos.mpr (div_lt_div_of_pos_left (by norm_num) u.pos (by linarith))
  obtain ⟨_,⟨W,supp,inv,rfl⟩,small⟩ := arbitrarilySmall ne nn kn step (sq_pos_of_pos diff)
  refine ⟨W,supp,inv,?_⟩
  intro x y xy f
  have line (a) : 0 ≤ ∑ b, (score G R d W a b)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have all : (score G R d W x y)^2 ≤ potential G R d W :=
    (single_le_sum (f := fun b => (score G R d W x b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ y)).trans
      (single_le_sum (f := fun a => ∑ b, (score G R d W a b)^2)
        (fun a _ => line a) (mem_univ x))
  have le : slope G R W x y ≤ 6/d := by
    have comp : score G R d W x y < 6/d - baseline d := by
      by_contra! bad
      exact (all.trans_lt small).not_ge (pow_le_pow_left₀ diff.le bad 2)
    have lb : slope G R W x y - baseline d ≤ score G R d W x y := le_max_right _ _
    linarith only [lb,comp]
  exact ((slope_spec u W x y).2 f xy).trans
    (mul_le_mul_of_nonneg_right le (jointEnergy_nonneg _ _ _))

structure Smoothing (G : SimpleGraph V) (R P : Weight V) (d μ : ℝ) : Prop where
  uniform : Uniform G R d
  pos : 0 < μ
  small : μ ≤ 1/2
  support : OnGraph G P
  invariant : Invariant G P
  lower : ∀ x y, R.w x y / 2 ≤ P.w x y
  cap : ∀ x y, P.w x y ≤ 1/d + μ
  dominates : ∀ f, R.energy f ≤ 2 * P.energy f
  gradient : ∀ x y, G.Adj x y → ∀ f,
    (R.avg f x - R.avg f y)^2 ≤ (54/(μ*d)) * P.energy f

theorem smoothing [Nonempty V] (u : Uniform G R d) (tr : VertexTransitive G)
    (mp : 0 < μ) (ms : μ ≤ 1/2) :
    ∃ W : Weight V, OnGraph G W ∧ Invariant G W ∧
      Smoothing G R (Metric.mix R W mp.le ms) d μ := by
  obtain ⟨W, supp, inv, low⟩ := chooseMiddle u tr
  refine ⟨W,supp,inv,u,mp,ms,Metric.mix_supp mp.le ms u.supp supp,
    Metric.mix_inv mp.le ms u.inv inv, Metric.mix_ge mp.le ms R W, ?_,
    Metric.mix_energy mp.le ms R W, ?_⟩
  · intro x y
    change (1-μ)*R.w x y + μ*W.w x y ≤ _
    linarith only [u.cap x y, mul_nonneg mp.le (R.nn x y),
      mul_le_mul_of_nonneg_left (Metric.entry_one W x y) mp.le]
  intro x y xy f
  have dp := u.pos
  have aux : (6/d)*jointEnergy R W f ≤
      (54/(μ*d))*(Metric.mix R W mp.le ms).energy f := by
    field_simp
    linarith only [comparison R W mp.le ms f]
  exact (low x y xy f).trans aux

namespace Smoothing

lemma pairs {I : Type} (H : Smoothing G R P d μ)
    (D : Eight.Pattern.Pairs I V) (eq : D.W = P)
    (adj : ∀ i, G.Adj (D.a i) (D.b i)) (pay : 54/(μ*d) ≤ D.τ) : Smooth D R := by
  intro i f
  rw [eq]
  exact (H.gradient _ _ (adj i) f).trans (mul_le_mul_of_nonneg_right pay (P.energy_nonneg _))

/-- Unweighted comparisons on a bounded-length walk can use the same
certificate, with a length-squared loss. -/
theorem along (H : Smoothing G R P d μ) {x y : V} (w : G.Walk x y) (f : V → ℝ) :
    (R.avg f x - R.avg f y)^2 ≤ (w.length:ℝ)^2 * (54/(μ*d)) * P.energy f := by
  let k := 54/(μ*d) * P.energy f
  have mp := H.pos
  have dp := H.uniform.pos
  have en := P.energy_nonneg f
  have kn : 0 ≤ k := by unfold k; positivity
  have bound {a b : V} (v : G.Walk a b) :
      |R.avg f a - R.avg f b| ≤ (v.length:ℝ) * Real.sqrt k := by
    induction v with
    | nil => simp
    | @cons a b c e w ih =>
      have one : |R.avg f a - R.avg f b| ≤ Real.sqrt k := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (H.gradient _ _ e f)
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [abs_sub_le (R.avg f a) (R.avg f b) (R.avg f c), one, ih]
  have sq := pow_le_pow_left₀ (abs_nonneg _) (bound w) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt kn] at sq
  rw [mul_assoc]
  exact sq

end Smoothing
end VTHam.Layers
end

/-!
# A3. Small binary cuts

The preliminary count of at most 256 E exceptions from the connected-graph
argument implies pointwise proximity of the uniform average to a common bit.
The L1 energy identity then improves the count to 5 E.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Metric

namespace VTHam.Layers.Smoothing

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R P : Weight V} {d μ : ℝ}

lemma exceptions (u : Uniform G R d) {F : V → ℝ} (bin : Orientation.Binary F)
    {z : ℝ} (bit : z = 0 ∨ z = 1) (x : V) :
    |R.avg F x - z| ≤ ((univ.filter fun v => F v ≠ z).card:ℝ) / d := by
  have eq : R.avg F x - z = ∑ y, R.w x y * (F y - z) := by
    rw [Weight.avg]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, R.stochastic, one_mul]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have bound (y : V) :
      |R.w x y * (F y-z)| ≤ if F y ≠ z then 1/d else 0 := by
    rw [abs_mul, abs_of_nonneg (R.nn x y)]
    split
    · have cap : |F y-z| ≤ 1 := by
        rcases bit with a|a <;> rcases bin y with h|h <;> norm_num [a,h]
      exact (mul_le_of_le_one_right (R.nn _ _) cap).trans (u.cap _ _)
    · next eq => simp [not_ne_iff.mp eq]
  refine (sum_le_sum fun y _ => bound y).trans_eq ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]

variable {k : ℕ}

theorem smallCut (H : Smoothing G R P (k:ℝ) μ) (conn : G.Connected)
    (reg : Regular G k) {F : V → ℝ} (bin : Orientation.Binary F)
    (small : P.energy F ≤ μ*k/100000) :
    ∃ z : ℝ, (z = 0 ∨ z = 1) ∧
      ((univ.filter fun v => F v ≠ z).card:ℝ) ≤ 5*P.energy F ∧
      ∀ x, |R.avg F x - z| ≤ 5*P.energy F/k := by
  have dp := H.uniform.pos
  have mp := H.pos
  have size : P.energy F ≤ (k:ℝ)/200000 := by
    linarith only [small, mul_le_mul_of_nonneg_right H.small dp.le]
  have deg (x : V) : 256 * P.energy F < ((G.neighborSet x).ncard:ℝ) := by
    rw [reg x]
    linarith only [size,dp]
  have edge (x y : V) (xy : G.Adj x y) : |R.avg F x - R.avg F y| ≤ 1/8 := by
    have cap : (54/(μ*k))*P.energy F ≤ 54/100000 := by
      refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 54/(μ*k))).trans_eq ?_
      field_simp
    have sq := (H.gradient x y xy F).trans cap
    rw [abs_le]
    constructor <;> nlinarith only [sq]
  have high : ∑ x, (F x - R.avg F x)^2 ≤ 4*P.energy F := by
    linarith only [R.avg_error_sq F, H.dominates F]
  obtain ⟨z,bit,hz⟩ := smallcuts conn F (R.avg F) bin high deg edge
  let S := univ.filter fun v => F v ≠ z
  have close (v : V) : |R.avg F v - z| ≤ 1/10 := by
    refine (exceptions H.uniform bin bit v).trans ?_
    rw [div_le_iff₀ dp]
    linarith only [hz,size,dp]
  have paid (v : V) (hv : v ∈ S) : (4:ℝ)/5 ≤ |F v - R.avg F v| := by
    have ne := (mem_filter.mp hv).2
    have one : |F v-z| = 1 := by
      rcases bin v with a|a <;> rcases bit with b|b <;> simp_all only [a,b] <;> norm_num at *
    linarith only [one, abs_sub_le (F v) (R.avg F v) z, close v]
  have total : (S.card:ℝ) * (4/5) ≤ 4 * P.energy F := by
    calc
      _ = ∑ _v ∈ S, (4:ℝ)/5 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ S, |F v - R.avg F v| := sum_le_sum paid
      _ ≤ Weight.gap F (R.avg F) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => abs_nonneg _)
      _ = 2 * R.energy F := R.gap_binary bin
      _ ≤ _ := by linarith only [H.dominates F]
  have count : (S.card:ℝ) ≤ 5 * P.energy F := by linarith only [total]
  exact ⟨z, bit, count, fun x => (exceptions H.uniform bin bit x).trans
    (div_le_div_of_nonneg_right count dp.le)⟩

theorem commonBit (H : Smoothing G R P (k:ℝ) μ) (conn : G.Connected)
    (reg : Regular G k) {F : V → ℝ} (bin : Orientation.Binary F) :
    ∃ z : ℝ, (z = 0 ∨ z = 1) ∧
      ∀ x, |R.avg F x - z| ≤ 100000 * P.energy F / (μ*k) := by
  have dp := H.uniform.pos
  have mp := H.pos
  rcases le_or_gt (P.energy F) (μ*k/100000) with le|gt
  · obtain ⟨z,bit,_,bnd⟩ := H.smallCut conn reg bin le
    refine ⟨z, bit, fun x => (bnd x).trans ?_⟩
    field_simp
    linarith only [mul_le_mul_of_nonneg_right H.small (P.energy_nonneg F), P.energy_nonneg F]
  · refine ⟨0,Or.inl rfl,?_⟩
    intro x
    have unit := R.avg_unit (Weight.unit_of_binary bin) x
    rw [sub_zero, abs_of_nonneg unit.1]
    refine unit.2.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [gt]

end VTHam.Layers.Smoothing
end
end

section
/-!
# A2–A3. The common choice of parameters for one sampling round
-/

noncomputable section
open Finset Real Filter
open scoped Classical
open VT73 VT73.Nine
open VT73.Eight.Pattern.Model

namespace VTHam.Layers.Sampling

def coefficient : ℝ := 100 + |64 * (exponent 33 32 + 640 + 2)|
def quarter (k : ℝ) := 1 / Real.sqrt (Real.sqrt k)
def slack (k : ℝ) := 1 / k^320
def pay (k : ℝ) := 2 / k^640
def accuracy (k : ℝ) := Real.sqrt (log k/k)

lemma coefficient_big : 100 ≤ coefficient :=
  (add_zero (100:ℝ)).symm.trans_le (add_le_add le_rfl (abs_nonneg _))

lemma coefficient_pos : 0 < coefficient :=
  (by norm_num : (0:ℝ) < 100).trans_le coefficient_big

structure Ready (k : ℝ) : Prop where
  big : 4 ≤ k
  logbig : 1 ≤ log k
  room : coefficient * accuracy k ≤ quarter k / 4

lemma quarter_pos {k : ℝ} (kp : 0 < k) : 0 < quarter k := by
  unfold quarter
  positivity

lemma quarter_small {k : ℝ} (one : 1 ≤ k) : quarter k ≤ 1 := by
  have low : 1 ≤ √(√k) := by
    simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt one)
  exact (one_div_le_one_div_of_le zero_lt_one low).trans_eq (one_div_one)

lemma quarter_next {k : ℝ} (big : 4 ≤ k) : quarter (k^32) ≤ quarter k / 4 := by
  have one : 1 ≤ k := by linarith
  have kp : 0 < k := by linarith
  have q : √(√k) ≤ k := by
    have b : 1 ≤ √(√k) := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt one)
    calc
      _ ≤ (√(√k))^4 := le_self_pow₀ b (by decide)
      _ = k := by rw [show (4:ℕ) = 2*2 by decide, pow_mul,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt kp.le]
  have eq : √(√(k^32)) = k^8 := by
    rw [show (32:ℕ) = (8*2)*2 by decide, pow_mul, Real.sqrt_sq (by positivity),
      pow_mul, Real.sqrt_sq (by positivity)]
  unfold quarter
  rw [eq]
  have le : 4 * √(√k) ≤ k^8 := by
    calc
      _ ≤ k*k := mul_le_mul big q (by positivity) kp.le
      _ ≤ k^8 := by rw [← sq]; exact pow_le_pow_right₀ one (by decide)
  field_simp
  <;> linarith only [le]

/-- The numerical size threshold is absolute, before any layer widths. -/
theorem eventually_ready : ∀ᶠ k : ℝ in atTop, Ready k := by
  have grow : Tendsto (fun k : ℝ => √(√k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop (64*coefficient^2))]
    with k big large room
  refine ⟨big,large,?_⟩
  have kp : 0 < k := by linarith
  have cp := coefficient_pos
  let q := √(√k)
  have qp : 0 < q := by unfold q; positivity
  have power : q^4 = k := by
    unfold q
    rw [show (4:ℕ) = 2*2 by decide, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt kp.le]
  have cap : log k ≤ 4*q := by
    have eq := Real.log_pow q 4
    rw [power] at eq
    norm_num at eq
    linarith only [eq, Real.log_le_sub_one_of_pos qp]
  change 64*coefficient^2 ≤ q at room
  have key : 16*coefficient^2*log k ≤ q^2 := by
    linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ coefficient^2 from sq_nonneg _),
      mul_le_mul_of_nonneg_right room qp.le]
  have sqle : log k/k ≤ (1/(4*coefficient*q))^2 := by
    rw [← power] at key ⊢
    field_simp
    <;> linarith only [key]
  have root := Real.sqrt_le_sqrt sqle
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1/(4*coefficient*q))] at root
  calc
    _ ≤ coefficient * (1/(4*coefficient*q)) :=
      mul_le_mul_of_nonneg_left root cp.le
    _ = _ := by change coefficient * _ = (1/q)/4; field_simp

namespace Ready
variable {k : ℝ} (r : Ready k)
include r

lemma one : 1 ≤ k := by linarith only [r.big]
lemma pos : 0 < k := by linarith only [r.big]
lemma logpos : 0 < log k := zero_lt_one.trans_le r.logbig

lemma rates : Rates k (accuracy k) coefficient 32 640 := by
  have big : 1 ≤ coefficient := le_trans (by norm_num : (1:ℝ) ≤ 100) coefficient_big
  have sq : coefficient ≤ coefficient^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left coefficient_pos.le big
  have room : coefficient * accuracy k ≤ 1 := by
    refine r.room.trans ((div_le_self (quarter_pos r.pos).le (by norm_num)).trans ?_)
    exact quarter_small r.one
  have e : 0 < accuracy k := sqrt_pos.mpr (div_pos r.logpos r.pos)
  refine ⟨r.pos,r.logbig,e,coefficient_pos,room,by norm_num,
    le_trans (by norm_num : (32:ℝ) ≤ 100) (coefficient_big.trans sq),?_⟩
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine le_trans ?_ sq
  unfold coefficient
  rw [show 32 * (exponent 33 32 + 640 + 2) * 2 = 64 * (exponent 33 32 + 640 + 2) by ring]
  exact (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))

lemma scale : 1/k ≤ (accuracy k)^2/log k :=
  Nine.Interface.trial_scale r.logpos r.pos

lemma floor : k^(-(32:ℝ)) = 1/k^32 := by
  rw [Real.rpow_neg r.pos.le, one_div]
  norm_cast

lemma price : 2*k^(-(640:ℝ)) = pay k := by
  rw [Real.rpow_neg r.pos.le, pay, div_eq_mul_inv]
  norm_cast

lemma light : 2*slack k ≤ 1/k^32 := by
  have kp := r.pos
  have h : 2*k^32 ≤ k^320 :=
    (mul_le_mul_of_nonneg_right (by linarith only [r.big] : 2 ≤ k) (by positivity)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ r.one (by decide))
  unfold slack
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h

lemma slack_bound : 0 < slack k ∧ slack k ≤ 1/2 := by
  have kp := r.pos
  have h : 2 ≤ k^320 := (by linarith only [r.big] : 2 ≤ k).trans
    (le_self_pow₀ r.one (by decide))
  exact ⟨by unfold slack; positivity, one_div_le_one_div_of_le (by norm_num) h⟩

lemma pay_bound : pay k ≤ slack k / 2 := by
  have kp := r.pos
  have h : 4 ≤ k^320 := r.big.trans (le_self_pow₀ r.one (by decide))
  unfold pay slack
  rw [show (640:ℕ) = 320*2 by decide, pow_mul]
  have z : 0 < k^320 := by positivity
  generalize k^320 = m at h z ⊢
  field_simp
  <;> linarith only [h]

end Ready
end VTHam.Layers.Sampling
end
end

section
/-!
# A5. Transferring pair estimates to a binary extension

Every sum on a pair of vertex sets counts ordered pairs, including when
the sets agree. The two global energy sums have the usual factor one half.
All constants below are independent of the registered layer widths.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation

namespace VTHam.Layers.Extension

variable {V : Type} [Fintype V] (P : Weight V)

def integral (B C : Finset V) (h : V → V → ℝ) :=
  ∑ v ∈ B, ∑ w ∈ C, P.w v w * h v w

def variation (B C : Finset V) (F : V → ℝ) :=
  integral P B C fun v w => |F v - F w|

def K (a b : ℝ) := a*(1-b)+b*(1-a)

def mixed (B C : Finset V) (y : V → ℝ) :=
  integral P B C fun v w => K (y v) (y w)

def error (B : Finset V) (x y : V → ℝ) :=
  ∑ v ∈ B, |x v - y v|

def round (t : ℝ) : ℝ := if 1/2 ≤ t then 1 else 0

def majority (y : V → ℝ) (v : V) := round (y v)

def extend (U : Finset V) (x y : V → ℝ) (v : V) :=
  if v ∈ U then x v else majority y v

lemma round_binary (a : ℝ) : round a = 0 ∨ round a = 1 := by
  unfold round
  split <;> simp

lemma extend_binary {U : Finset V} {x y : V → ℝ} (h : Binary x) :
    Binary (extend U x y) := by
  intro v
  unfold extend
  split
  · exact h v
  · exact round_binary _

lemma K_nn {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ K a b :=
  add_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (mul_nonneg hb.1 (sub_nonneg.mpr ha.2))

lemma rounded {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |round a - round b| ≤ 2*K a b := by
  have nn := K_nn ha hb
  unfold K at nn
  unfold round K
  split <;> split
  · next h k =>
    simp only [sub_self,abs_zero]
    linarith only [nn]
  · next h k =>
    norm_num
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge k))]
  · next h k =>
    norm_num
    linarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (le_of_not_ge h))]
  · next h k =>
    simp only [sub_self,abs_zero]
    linarith only [nn]

lemma round_close {a : ℝ} (t : ℝ) (h : a = 0 ∨ a = 1) : |a-round t| ≤ 2*|a-t| := by
  rcases h with rfl|rfl <;> unfold round <;> split
  · next e => norm_num; linarith only [e,le_abs_self t]
  · simp
  · simp
  · next e => norm_num; linarith only [e,le_abs_self (1-t)]

lemma K_close {a b s t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
    K a b ≤ |s-a| + |s-t| + |t-b| := by
  have ab := mul_nonneg ha.1 hb.1
  have rest := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  have left := mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
  have right := mul_nonneg hb.1 (sub_nonneg.mpr ha.2)
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    norm_num [K,abs_of_nonneg ha.1,abs_of_nonneg hb.1,
      abs_of_nonneg (sub_nonneg.mpr ha.2),abs_of_nonneg (sub_nonneg.mpr hb.2)] <;>
    linarith only [ab,rest,left,right,ha.1,hb.1,ha.2,hb.2]

lemma binary_abs {F : V → ℝ} (bin : Binary F) (v w : V) :
    |F v-F w| = (F v-F w)^2 := by
  rcases bin v with a|a <;> rcases bin w with b|b <;> norm_num [a,b]

lemma global {F : V → ℝ} (bin : Binary F) :
    variation P univ univ F = 2*P.energy F := by
  simp only [variation,integral,binary_abs bin,Weight.energy,Weight.cross,Weight.localCost]
  ring

lemma variation_nn (B C : Finset V) (F : V → ℝ) : 0 ≤ variation P B C F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (P.nn _ _) (abs_nonneg _)

lemma error_nn (B : Finset V) (x y : V → ℝ) : 0 ≤ error B x y := by
  unfold error
  positivity

lemma dominated {B C : Finset V} {a b : ℝ} {u v : V → ℝ} {h k : V → V → ℝ}
    (rows : ∀ x, P.mass x C ≤ b) (cols : ∀ x, P.mass x B ≤ a)
    (un : ∀ x, 0 ≤ u x) (vn : ∀ y, 0 ≤ v y)
    (bound : ∀ x ∈ B, ∀ y ∈ C, h x y ≤ k x y + u x + v y) :
    integral P B C h ≤ integral P B C k +
      b * (∑ x ∈ B, u x) + a * (∑ y ∈ C, v y) := by
  have left : (∑ x ∈ B, ∑ y ∈ C, P.w x y * u x) ≤ b * ∑ x ∈ B, u x := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (rows x) (un x)
  have right : (∑ x ∈ B, ∑ y ∈ C, P.w x y * v y) ≤ a * ∑ y ∈ C, v y := by
    rw [sum_comm,Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    simp only [P.symm _ y,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (cols y) (vn y)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl left) right)
  simp only [integral,← sum_add_distrib]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (bound x hx y hy) (P.nn _ _)

end VTHam.Layers.Extension
end

/-!
# A5. A single extension controls all registered pairs of layers

The global pair never needs a separate concentration test. The change
from the majority function is supported in the receiver.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation

namespace VTHam.Layers.Extension

variable {V : Type} [Fintype V] {P : Weight V}
  {U B C : Finset V} {x y : V → ℝ} {p e b c : ℝ}

structure Receiver (P : Weight V) (U : Finset V) (x y : V → ℝ) (p e : ℝ) : Prop where
  pos : 0 < p
  cap : p ≤ 1
  bin : Binary x
  unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1
  mass : ∀ v, P.mass v U ≤ 2*p
  energy : variation P U U x = 2*p*e
  close : error U x y ≤ 8*e
  lower : p^2 * (mixed P univ univ y - P.energy (extend U x y) / 1000) ≤ mixed P U U y

structure Compatible (P : Weight V) (U : Finset V) (p : ℝ) (B : Finset V) (b : ℝ) : Prop where
  nn : 0 ≤ b
  width : Disjoint U B ∨ p ≤ b
  mass : ∀ v, P.mass v B ≤ 2*b

namespace Receiver
variable (h : Receiver P U x y p e)
include h

lemma nonneg : 0 ≤ e := by linarith only [error_nn U x y,h.close]

lemma normalized : p * (e/p) = e := by
  have pp := h.pos
  field_simp

lemma inside : mixed P U U y ≤ 34*p*e := by
  have bound : mixed P U U y ≤ variation P U U x +
      2*p*error U x y + 2*p*error U x y := by
    refine dominated P (u := fun v => |x v-y v|) (v := fun v => |x v-y v|)
      h.mass h.mass (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) ?_
    intro a _ b _
    have le := K_close (h.unit a) (h.unit b) (h.bin a) (h.bin b)
    linarith only [le]
  linarith only [bound,h.energy,mul_le_mul_of_nonneg_left h.close h.pos.le]

lemma change (q : Compatible P U p B b) :
    error B (extend U x y) (majority y) ≤ 16*b*(e/p) := by
  have pp := h.pos
  have en := h.nonneg
  rcases q.width with dis|wide
  · have eq : error B (extend U x y) (majority y) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      have out := disjoint_left.mp dis.symm hv
      simp [extend,out]
    have bn := q.nn
    rw [eq]
    positivity
  · have all : error B (extend U x y) (majority y) ≤ error U x (majority y) := by
      unfold error
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun v _ _ => abs_nonneg _)) ?_
      refine le_of_eq ?_
      rw [← sum_subset (subset_univ U)
        (f := fun v => |extend U x y v - majority y v|)
        (fun v _ hv => by simp [extend,hv])]
      exact sum_congr rfl fun v hv => by simp [extend,hv]
    have close : error U x (majority y) ≤ 2 * error U x y := by
      rw [error, error, Finset.mul_sum]
      exact sum_le_sum fun v _ => round_close (y v) (h.bin v)
    linarith only [all,close,h.close,h.normalized,
      mul_le_mul_of_nonneg_right wide (div_nonneg en pp.le)]

lemma shifted (a : Compatible P U p B b) (d : Compatible P U p C c) :
    variation P B C (extend U x y) ≤
      2 * mixed P B C y + 64*b*c*(e/p) := by
  let F := extend U x y
  let f := majority y
  have bound : variation P B C F ≤ variation P B C f +
      2*c * error B F f + 2*b * error C F f := by
    refine dominated P (u := fun v => |F v-f v|) (v := fun v => |F v-f v|)
      d.mass a.mass (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) ?_
    intro v _ w _
    have a1 := abs_sub_le (F v) (f v) (F w)
    have a2 := abs_sub_le (f v) (f w) (F w)
    rw [abs_sub_comm (f w) (F w)] at a2
    linarith only [a1,a2]
  have core : variation P B C f ≤ 2*mixed P B C y := by
    simp only [variation,mixed,integral,Finset.mul_sum]
    refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rounded (h.unit v) (h.unit w)) (P.nn v w)
  unfold F at bound
  unfold f at bound core
  linarith only [bound,core,mul_le_mul_of_nonneg_left (h.change a) d.nn,
    mul_le_mul_of_nonneg_left (h.change d) a.nn]

theorem global_bounds :
    P.energy (extend U x y) ≤ 67*(e/p) ∧ mixed P univ univ y ≤ 35*(e/p) := by
  have full : Compatible P U p univ 1 := by
    refine ⟨zero_le_one,Or.inr h.cap,?_⟩
    intro v
    rw [Weight.mass,P.stochastic]
    norm_num
  have le := h.shifted full full
  rw [global P (extend_binary h.bin)] at le
  have mid : mixed P univ univ y - P.energy (extend U x y) / 1000 ≤ 34*(e/p) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h.pos)).mp
    refine (h.lower.trans h.inside).trans_eq ?_
    linarith only [congrArg (fun z => p*z) h.normalized]
  constructor <;> linarith only [le,mid,div_nonneg h.nonneg h.pos.le]

theorem pair_bound (a : Compatible P U p B b) (d : Compatible P U p C c)
    (upper : mixed P B C y ≤ b*c*(2*mixed P univ univ y + P.energy (extend U x y)/1000)) :
    variation P B C (extend U x y) ≤ 205*b*c*(e/p) := by
  have bc := mul_nonneg a.nn d.nn
  have growth : 2*mixed P univ univ y + P.energy (extend U x y)/1000 ≤ 141/2*(e/p) := by
    obtain ⟨A,D⟩ := h.global_bounds
    linarith only [A,D,div_nonneg h.nonneg h.pos.le]
  linarith only [h.shifted a d,upper,mul_le_mul_of_nonneg_left growth bc]

end Receiver
end VTHam.Layers.Extension
end

/-!
# A5. The endpoint averages and their errors

Only the receiver's original bits enter the local average. The selector
kernel A may discard repeated colours. It need not be stochastic.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation

namespace VTHam.Layers.Extension

variable {V : Type} [Fintype V] {A : V → V → ℝ} {P R : Weight V}
    {U B : Finset V} {x F : V → ℝ} {p e z : ℝ}

def density (A : V → V → ℝ) (U : Finset V) (v : V) := ∑ a ∈ U, A v a

def fraction (A : V → V → ℝ) (U : Finset V) (x : V → ℝ) (v : V) :=
  (∑ a ∈ U, A v a * x a) / density A U v

structure Local (A : V → V → ℝ) (U : Finset V) (R : Weight V) (p : ℝ) : Prop where
  pos : 0 < p
  nn : ∀ v a, 0 ≤ A v a
  below : ∀ v a, A v a ≤ R.w v a
  supply : ∀ v, p/2 ≤ density A U v

lemma binary_average (R : Weight V) (b : Binary F) (bit : z = 0 ∨ z = 1) (v : V) :
    ∑ a, R.w v a * |F a-z| = |R.avg F v - z| := by
  have room := R.avg_unit (Weight.unit_of_binary b) v
  rcases bit with rfl|rfl
  · simp only [sub_zero]
    rw [abs_of_nonneg room.1,Weight.avg]
    exact sum_congr rfl fun a _ => by rw [abs_of_nonneg (Weight.unit_of_binary b a).1]
  · have flip (a) : |F a-1| = 1 - F a := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Weight.unit_of_binary b a).2),neg_sub]
    rw [abs_of_nonpos (sub_nonpos.mpr room.2),neg_sub]
    simp only [flip,mul_sub,mul_one,sum_sub_distrib,R.stochastic,Weight.avg]

lemma point_error (R : Weight V) (b : Binary F) (v : V) :
    |F v - R.avg F v| = ∑ a, R.w v a * |F v-F a| := by
  rw [abs_sub_comm,← binary_average R b (b v)]
  exact sum_congr rfl fun a _ => by rw [abs_sub_comm]

lemma residual_bound (b : Binary F) (le : ∀ v a, R.w v a / 2 ≤ P.w v a) (B : Finset V) :
    (∑ v ∈ B, (F v - R.avg F v)^2) ≤ 2 * variation P B univ F := by
  rw [variation,integral,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  have r := R.avg_unit (Weight.unit_of_binary b) v
  have x := Weight.unit_of_binary b v
  have cap : |F v - R.avg F v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [r.1,r.2,x.1,x.2]
  have sq : (F v - R.avg F v)^2 ≤ |F v - R.avg F v| := by
    rw [← sq_abs,pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) cap
  refine sq.trans ?_
  rw [point_error R b,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [le v a]) (abs_nonneg _)

namespace Local
variable (h : Local A U R p)
include h

lemma positive (v) : 0 < density A U v := (half_pos h.pos).trans_le (h.supply v)

lemma unit (bin : Binary x) (v : V) :
    0 ≤ fraction A U x v ∧ fraction A U x v ≤ 1 := by
  unfold fraction
  exact ⟨div_nonneg (sum_nonneg fun a _ =>
    mul_nonneg (h.nn v a) (Weight.unit_of_binary bin a).1) (h.positive v).le,
    (div_le_one (h.positive v)).mpr (sum_le_sum fun a _ =>
      mul_le_of_le_one_right (h.nn v a) (Weight.unit_of_binary bin a).2)⟩

lemma diff (v : V) (x : V → ℝ) (z : ℝ) :
    p/2 * |fraction A U x v - z| ≤ ∑ a ∈ U, A v a * |x a - z| := by
  have eq : density A U v * (fraction A U x v - z) = ∑ a ∈ U, A v a * (x a - z) := by
    unfold fraction
    rw [mul_sub,mul_div_cancel₀ _ (h.positive v).ne']
    simp only [density,mul_sub,sum_sub_distrib,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (h.supply v) (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (h.positive v), ← abs_mul,eq]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun a _ => by rw [abs_mul,abs_of_nonneg (h.nn _ _)]

lemma bound (b : Binary F) (bit : z = 0 ∨ z = 1) (same : ∀ a ∈ U, x a = F a) (v : V) :
    |fraction A U x v - z| ≤ 2 * |R.avg F v - z| / p := by
  have le : p/2 * |fraction A U x v - z| ≤ |R.avg F v - z| := by
    refine (h.diff v x z).trans ?_
    rw [← binary_average R b bit]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun a _ _ => mul_nonneg (R.nn _ _) (abs_nonneg _)))
    refine sum_le_sum fun a ha => ?_
    rw [same a ha]
    exact mul_le_mul_of_nonneg_right (h.below _ _) (abs_nonneg _)
  rw [le_div_iff₀ h.pos]
  linarith only [le]

lemma close (le : ∀ v a, R.w v a / 2 ≤ P.w v a)
    (energy : variation P U U x = 2*p*e) : error U x (fraction A U x) ≤ 8*e := by
  have h1 : p/2 * error U x (fraction A U x) ≤ 2 * variation P U U x := by
    simp only [error,variation,integral,Finset.mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [abs_sub_comm]
    refine (h.diff v x (x v)).trans (sum_le_sum fun a _ => ?_)
    rw [abs_sub_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.below v a,le v a]) (abs_nonneg _)
  apply (mul_le_mul_iff_right₀ h.pos).mp
  linarith only [h1,energy]

end Local
end VTHam.Layers.Extension
end

/-!
# A5. The signed margin and the endpoint allowance
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation

namespace VTHam.Layers.Extension

variable {V : Type} [Fintype V] {P R : Weight V}
  {U B C : Finset V} {x y σ : V → ℝ} {p e b c τ : ℝ}

def signed (σ : V → ℝ) (S : Finset V) (F : V → ℝ) := ∑ v ∈ S, σ v * F v

def weighted (P : Weight V) (σ : V → ℝ) (S : Finset V) (p : ℝ) (F : V → ℝ) :=
  ∑ v ∈ S, σ v * (P.mass v S / p) * F v

def Tested (P : Weight V) (σ : V → ℝ) (U : Finset V) (x y : V → ℝ) (p : ℝ) :=
  |signed σ U y - p*signed σ univ y| ≤ p / 4096 * P.energy (extend U x y) ∧
  |weighted P σ U p y - p*signed σ univ y| ≤
    p / 4096 * P.energy (extend U x y) + p/1024 * mixed P univ univ y

def Upper (P : Weight V) (U : Finset V) (x y : V → ℝ)
    (B C : Finset V) (b c : ℝ) :=
  mixed P B C y ≤ b*c*(2*mixed P univ univ y + P.energy (extend U x y)/1000)

namespace Receiver
variable (h : Receiver P U x y p e)
include h

lemma scaled :
    p * P.energy (extend U x y) ≤ 67*e ∧ p * mixed P univ univ y ≤ 35*e := by
  obtain ⟨A,D⟩ := h.global_bounds
  constructor <;> linarith only [mul_le_mul_of_nonneg_left A h.pos.le,
    mul_le_mul_of_nonneg_left D h.pos.le,h.normalized]

lemma margin (side : ∀ v, |σ v| = 1)
    (near : ∀ v ∈ U, |1 - P.mass v U / p| ≤ 1/64)
    (test : Tested P σ U x y p) :
    signed σ U x ≤ weighted P σ U p x + e/4 := by
  have eq : (signed σ U x - weighted P σ U p x) - (signed σ U y - weighted P σ U p y) =
      ∑ v ∈ U, σ v * (1-P.mass v U/p) * (x v-y v) := by
    simp only [signed,weighted,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have cost : (signed σ U x - weighted P σ U p x) -
      (signed σ U y - weighted P σ U p y) ≤ 1/64 * error U x y := by
    rw [eq,error,Finset.mul_sum]
    refine sum_le_sum fun v hv => (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,side,one_mul]
    exact mul_le_mul_of_nonneg_right (near v hv) (abs_nonneg _)
  have lower := (abs_le.mp test.2).1
  have upper := (abs_le.mp test.1).2
  obtain ⟨A,D⟩ := h.scaled
  linarith only [lower,upper,cost,A,D,h.close,h.nonneg]

lemma massCut (a : Compatible P U p B b) (up : Upper P U x y B univ b 1) :
    variation P B univ (extend U x y) ≤ 205*b*(e/p) := by
  have full : Compatible P U p univ 1 := by
    refine ⟨zero_le_one,Or.inr h.cap,?_⟩
    intro v
    rw [Weight.mass,P.stochastic]
    norm_num
  simpa only [mul_one] using h.pair_bound a full up

lemma residual (le : ∀ v w, R.w v w/2 ≤ P.w v w)
    (a : Compatible P U p B b) (up : Upper P U x y B univ b 1) :
    (∑ v ∈ B, (extend U x y v - R.avg (extend U x y) v)^2) ≤ 410*b*(e/p) := by
  linarith only [residual_bound (F := extend U x y) (extend_binary h.bin) le B,h.massCut a up]

lemma penalty (le : ∀ v w, R.w v w/2 ≤ P.w v w)
    (up : Upper P U x y U univ p 1) (rate : τ ≤ p) :
    e + 32*(τ*P.energy (extend U x y) +
      ∑ v ∈ U, (extend U x y v - R.avg (extend U x y) v)^2) ≤ 15265*e := by
  have a : Compatible P U p U p := ⟨h.pos.le,Or.inr le_rfl,h.mass⟩
  have r := h.residual le a up
  linarith only [r,h.normalized,h.scaled.1,mul_le_mul_of_nonneg_right rate (P.energy_nonneg (extend U x y))]

end Receiver
end VTHam.Layers.Extension
end

/-!
# A5. Costs of the frozen vertices

The comparison walk R controls the number of exceptional vertices.
Only the residual of the middle walk W appears in the second term of
the frozen cost. Its aggregate is controlled independently of |B|.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation

namespace VTHam.Layers.Extension

variable {V : Type} [Fintype V] {A : V → V → ℝ} {R W P : Weight V}
  {U B : Finset V} {x F y : V → ℝ} {p μ z b : ℝ}

def rowGap (P : Weight V) (F : V → ℝ) (v : V) :=
  ∑ w, P.w v w * |F v-F w|

def frozenCost (P : Weight V) (B : Finset V) (F : V → ℝ) (z : ℝ) :=
  ∑ v ∈ B, (|F v-z| + rowGap P F v)

lemma row_bound (P : Weight V) (F : V → ℝ) (z : ℝ) (v : V) :
    rowGap P F v ≤ |F v-z| + P.avg (fun w => |F w-z|) v := by
  have eq : ∑ w, P.w v w * |F v-z| = |F v-z| := by rw [← sum_mul,P.stochastic,one_mul]
  refine le_trans ?_ (add_le_add eq.le le_rfl)
  rw [Weight.avg,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_add,abs_sub_comm (F w)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le (F v) z (F w)) (P.nn _ _)

lemma mix_excess (R W : Weight V) (mn : 0 ≤ μ) (ms : μ ≤ 1/2)
    (bin : Binary F) (bit : z = 0 ∨ z = 1) (near : ∀ w, |R.avg F w - z| ≤ b) (v : V) :
    (Metric.mix R W mn ms).avg (fun w => |F w-z|) v ≤
      b + μ * W.avg (fun w => |F w - R.avg F w|) v := by
  have r : R.avg (fun w => |F w-z|) v ≤ b :=
    (binary_average R bin bit v).trans_le (near v)
  have w : W.avg (fun w => |F w-z|) v ≤ W.avg (fun w => |F w - R.avg F w|) v + b := by
    have eq : ∑ u, W.w v u * b = b := by rw [← sum_mul,W.stochastic,one_mul]
    refine le_trans ?_ (add_le_add le_rfl eq.le)
    rw [Weight.avg,Weight.avg,← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add le_rfl (near u))) (W.nn _ _)
  rw [Metric.mix_avg]
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ 1-μ by linarith),
    mul_le_mul_of_nonneg_left w mn]

lemma frozen (h : Local A U R p) (bin : Binary x) (bit : z = 0 ∨ z = 1)
    (mn : 0 ≤ μ) (ms : μ ≤ 1/2) (W : Weight V)
    (eq : y = fraction A U x) (ext : F = extend U x y)
    (near : ∀ v, |R.avg F v - z| ≤ b) (out : Disjoint U B) :
    frozenCost (Metric.mix R W mn ms) B F z ≤
      (B.card:ℝ) * (b + 8*b/p) + 4*μ*(Metric.mix R W mn ms).energy F := by
  have binF : Binary F := by rw [ext]; exact extend_binary bin
  have same : ∀ a ∈ U, x a = F a := fun a ha => by simp [ext,extend,ha]
  let r (v) := |F v - R.avg F v|
  have row (v) (hv : v ∈ B) :
      |F v-z| + rowGap (Metric.mix R W mn ms) F v ≤ b+8*b/p + μ*W.avg r v := by
    have notin := disjoint_left.mp out.symm hv
    have close : |y v-z| ≤ 2*b/p := by
      rw [eq]
      exact (h.bound binF bit same v).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (near v) (by norm_num)) h.pos.le)
    have bound : |F v-z| ≤ 2 * |y v-z| := by
      rw [ext,extend,if_neg notin,abs_sub_comm,abs_sub_comm (y v)]
      exact round_close _ bit
    have le := mix_excess R W mn ms binF bit near v
    have scale : 8*b/p = 4*(2*b/p) := by ring
    unfold r
    linarith only [bound,close,scale,le,row_bound (Metric.mix R W mn ms) F z v]
  have total : (∑ v ∈ B, W.avg r v) ≤ 4*(Metric.mix R W mn ms).energy F := by
    have bn (v) : 0 ≤ W.avg r v :=
      sum_nonneg fun _ _ => mul_nonneg (W.nn _ _) (abs_nonneg _)
    have eq : ∑ v, W.avg r v = 2*R.energy F := (W.avg_total r).trans (R.gap_binary binF)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => bn v)).trans ?_
    linarith only [eq,Metric.mix_energy mn ms R W F]
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left total mn]

end VTHam.Layers.Extension
end
end

section
/-!
# A2. A bounded difference estimate with mean resampling costs

Each fresh value is drawn from the full product space. The operation
`mix {k}` keeps only coordinate k of the fresh draw. This avoids
conditional distributions, including conditioning on an event of mass zero.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73.Simplified VT73.Selection VT73.Sample

namespace VTHam.Layers

variable {I : Type} [Fintype I] {Q : I → Type} [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ} {f : (∀ i, Q i) → ℝ} {b : ℝ} {a : I → ℝ}

def Resampling (p : (i : I) → Q i → ℝ) (f : (∀ i, Q i) → ℝ)
    (S : Finset I) (b : ℝ) (a : I → ℝ) : Prop :=
  ∀ k ∈ S, ∀ x,
    (∀ y z, |f (mix {k} y x) - f (mix {k} z x)| ≤ b) ∧
    E p (fun y => E p (fun z => |f (mix {k} y x) - f (mix {k} z x)|)) ≤ a k

namespace Resampling

lemma exchangeE (p : (i : I) → Q i → ℝ) (g : (∀ i, Q i) → (∀ i, Q i) → ℝ) :
    E p (fun x => E p (g x)) = E p (fun y => E p (fun x => g x y)) := by
  simp only [E, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => by ring)

lemma absE (hp : ∀ i, p i ∈ laws (Q i)) (g : (∀ i, Q i) → ℝ) :
    |E p g| ≤ E p (fun x => |g x|) := by
  unfold E
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_of_nonneg (joint_pos p hp x)]

lemma switched {j k : I} (hne : j ≠ k) (x y z : ∀ i, Q i) :
    mix {k} z (mix {j} y x) = mix {j} y (mix {k} z x) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [mix, hne]
  · simp [mix, hi]

/-- Averaging out one input preserves the other resampling bounds.
The same replacement for k is used on both sides of the difference. -/
theorem average {S : Finset I} {k : I} (h : Resampling p f (insert k S) b a)
    (hp : ∀ i, p i ∈ laws (Q i)) (out : k ∉ S) :
    Resampling p (redraw p {k} f) S b a := by
  intro j hj x
  have ne : j ≠ k := fun e => out (e ▸ hj)
  let d (y z v : ∀ i, Q i) :=
    |f (mix {j} y (mix {k} v x)) - f (mix {j} z (mix {k} v x))|
  have source (v) := h j (mem_insert_of_mem hj) (mix {k} v x)
  have step (y z) :
      |redraw p {k} f (mix {j} y x) - redraw p {k} f (mix {j} z x)| ≤
      E p (d y z) := by
    unfold redraw
    rw [← E_sub]
    refine (absE hp _).trans_eq ?_
    exact E_congr p (fun v => by simp only [d, switched ne])
  constructor
  · intro y z
    exact (step y z).trans ((E_le hp (fun v => (source v).1 y z)).trans_eq (E_const hp b))
  · refine (E_le hp (fun y => E_le hp (step y))).trans ?_
    have flip (y) := exchangeE p (d y)
    simp_rw [flip]
    rw [exchangeE p (fun y v => E p (fun z => d y z v))]
    exact (E_le hp (fun v => (source v).2)).trans_eq (E_const hp _)

/-- A single centered exponential moment. -/
theorem oneMoment (hp : ∀ i, p i ∈ laws (Q i)) (g : (∀ i, Q i) → ℝ)
    {B t : ℝ} (hb : 0 ≤ b) (small : |t| * b ≤ 1)
    (cap : ∀ y z, |g y - g z| ≤ b)
    (mean : E p (fun y => E p (fun z => |g y - g z|)) ≤ B) :
    E p (fun y => exp (t * (g y - E p g))) ≤ exp (t^2 * b * B) := by
  let d (y) := g y - E p g
  have bound (y) : |d y| ≤ E p (fun z => |g y - g z|) := by
    have av : E p (fun z => g y - g z) = d y := by rw [E_sub, E_const hp]
    exact av ▸ absE hp (fun z => g y - g z)
  have inc (y) : |d y| ≤ b :=
    (bound y).trans ((E_le hp (fun z => cap y z)).trans_eq (E_const hp b))
  have av : E p d = 0 := by unfold d; rw [E_sub, E_const hp, sub_self]
  have absAv : E p (fun y => |d y|) ≤ B := (E_le hp bound).trans mean
  have est (y) : exp (t * d y) ≤ 1 + t * d y + (t^2 * b) * |d y| := by
    have lt1 : |t * d y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (inc y) (abs_nonneg _)).trans small
    refine (exp_quad lt1).trans (add_le_add le_rfl ?_)
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      (d y)^2 = |d y| * |d y| := by rw [← sq, sq_abs]
      _ ≤ b * |d y| := mul_le_mul_of_nonneg_right (inc y) (abs_nonneg _)
  refine (E_le hp est).trans ?_
  rw [E_add, E_add, E_const hp, E_mul, E_mul, av, mul_zero, add_zero, add_comm]
  exact (add_le_add (mul_le_mul_of_nonneg_left absAv
    (mul_nonneg (sq_nonneg _) hb)) le_rfl).trans (Real.add_one_le_exp _)

/-- Eliminate the random coordinates, one at a time. -/
theorem moment (hp : ∀ i, p i ∈ laws (Q i)) {S : Finset I}
    (h : Resampling p f S b a) (reads : Reads S f)
    {t : ℝ} (hb : 0 ≤ b) (small : |t| * b ≤ 1) :
    E p (fun x => exp (t * (f x - E p f))) ≤ exp (t^2 * b * ∑ k ∈ S, a k) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have eq (x) : f x = E p f := by
      have const : f = (fun _ => f x) := funext fun y =>
        reads y x fun i hi => ((notMem_empty i) hi).elim
      exact (E_const hp (f x)).symm.trans (congrArg (E p) const.symm)
    simpa only [eq, sub_self, mul_zero, exp_zero, E_const hp, sum_empty] using
      (le_refl (E p (fun _ => (1:ℝ))))
  | @insert k S out ih =>
    let g := redraw p {k} f
    have red : Reads S g := by
      simpa [out, g] using redraw_reads p reads k
    have m := ih (h.average hp out) red
    have cen : E p g = E p f := redraw_E hp {k} f
    let F (x) := exp (t * (f x - E p f))
    have step (x) : redraw p {k} F x ≤
        exp (t^2*b*a k) * exp (t * (g x - E p g)) := by
      let u (y) := f (mix {k} y x)
      have inc := h k (mem_insert_self _ _) x
      have localBound := oneMoment hp u hb small inc.1 inc.2
      have fact (y) : F (mix {k} y x) =
          exp (t * (g x - E p g)) * exp (t * (u y - E p u)) := by
        rw [cen, ← Real.exp_add]
        have eq : E p u = g x := rfl
        rw [eq]
        unfold F u
        congr 1
        ring
      unfold redraw
      simp_rw [fact]
      rw [E_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right localBound (Real.exp_pos _).le
    calc
      E p F = E p (redraw p {k} F) := (redraw_E hp {k} F).symm
      _ ≤ E p (fun x => exp (t^2*b*a k) * exp (t * (g x - E p g))) := E_le hp step
      _ ≤ exp (t^2*b*a k) * exp (t^2*b*∑ i ∈ S, a i) := by
        rw [E_mul]
        exact mul_le_mul_of_nonneg_left m (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, sum_insert out, mul_add]

theorem concentration (hp : ∀ i, p i ∈ laws (Q i))
    (h : Resampling p f univ b a) (bp : 0 < b) {z : ℝ} (zp : 0 < z)
    (an : 0 ≤ ∑ i, a i) :
    prob p (fun x => z ≤ |f x - E p f|) ≤
      2 * exp (-(z^2 / (4 * b * ((∑ i, a i) + z)))) := by
  let A := ∑ i, a i
  change 0 ≤ A at an
  let t := z / (2 * b * (A + z))
  have tp : 0 < t := by unfold t; positivity
  have small : |t| * b ≤ 1 := by
    rw [abs_of_pos tp, show t * b = z / (2 * (A+z)) by unfold t; field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith only [an, zp]
  have reads : Reads univ f := fun x y same => congrArg f (funext fun i => same i (mem_univ _))
  have pos := moment hp h reads bp.le small
  have neg := moment hp h reads (t := -t) bp.le (by simpa using small)
  have mark := exp_markov hp (fun x => f x - E p f) (u := z) tp.le
  rw [neg_sq] at neg
  have sum := mark.trans (add_le_add pos neg)
  rw [← two_mul] at sum
  have aux : t^2 * b * A ≤ t * z / 2 := by
    calc
      _ ≤ t^2 * b * (A+z) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zp.le) (by positivity)
      _ = _ := by unfold t; field_simp
  have idt : t*z/2 = z^2 / (4*b*(A+z)) := by unfold t; field_simp; norm_num
  apply (mul_le_mul_iff_left₀ (exp_pos (t*z))).mp
  refine sum.trans ?_
  rw [mul_assoc (2:ℝ) (exp _), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    change t^2 * b * A ≤ -(z^2 / (4*b*(A+z))) + t*z
    linarith only [aux, idt])) (by norm_num)

end Resampling
end VTHam.Layers
end

/-!
# A2. Selection with arbitrary resampling tests

No independence is assumed between the coefficients.  For each word, an
arbitrary set of input coordinates can be exposed before applying the tail
bound.  All exposed inputs still enter the local lemma incidences.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73
open VT73.Eight.Pattern VT73.Eight.Pattern.Model
open VT73.Simplified VT73.Selection VT73.Sample
open VT73.Nine

namespace VTHam.Layers
variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {R : Weight V} {Λ e c A B : ℝ}

/-- Resample S, retaining all inputs outside S. -/
theorem conditionOn {bad : (∀ t, Q t) → Prop} {K : ℝ}
    (hp : ∀ t, p t ∈ laws (Q t)) (S : Finset T)
    (h : ∀ x, prob p (fun y => bad (mix S y x)) ≤ K) : prob p bad ≤ K := by
  let f (x) : ℝ := if bad x then 1 else 0
  have all : prob p bad = E p f := by simp [prob, E, f]
  have part (x) : redraw p S f x = prob p (fun y => bad (mix S y x)) := by
    simp [prob, redraw, E, f]
  rw [all, ← redraw_E hp S]
  exact (E_le hp (fun x => (part x).trans_le (h x))).trans_eq (E_const hp K)

private lemma exponent_bound {K M b z a : ℝ} (lp : 0 < log Λ) (ep : 0 < e)
    (cp : 0 < c) (small : c*e ≤ 1) (hb : 0 < b) (ha : 0 ≤ a)
    (two : 2 ≤ K) (amt : a ≤ M*K) (size : b * log Λ * (M+1) ≤ e^2)
    (zeq : z = c*e*(K-1)) :
    (log Λ) * (c^2*K/32) ≤ z^2 / (4*b*(a+z)) := by
  have kp : 0 < K := by linarith
  have kp' : 0 < K-1 := by linarith
  have zp : 0 < z := by rw [zeq]; positivity
  have hi : z ≤ K := by
    rw [zeq]
    linarith only [mul_le_mul_of_nonneg_right small kp'.le]
  have lo : c*e*K/2 ≤ z := by
    rw [zeq]
    linarith only [mul_le_mul_of_nonneg_left two (mul_pos cp ep).le]
  have mid : b * log Λ * (a+z) ≤ e^2 * K :=
    calc
      _ ≤ b * log Λ * ((M+1)*K) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [amt,hi]
      _ ≤ _ := by
        rw [← mul_assoc (b * log Λ)]
        exact mul_le_mul_of_nonneg_right size kp.le
  rw [le_div_iff₀ (by positivity)]
  have p1 := mul_le_mul_of_nonneg_left mid (show 0 ≤ c^2*K by positivity)
  have p2 := pow_le_pow_left₀ (by positivity) lo 2
  linarith only [p1,p2,sq_nonneg z]

/-- An exact quantitative form of the sufficient hypothesis for one
irreducible word. The parameter M can differ between words and outcomes. -/
def Concentrates (p : (t : T) → Q t → ℝ) (f : (∀ t, Q t) → ℝ)
    (Λ e K : ℝ) : Prop :=
  ∃ S : Finset T, ∀ x,
    E p (fun y => f (mix S y x)) = 0 ∧
    ∃ (b M : ℝ) (a : T → ℝ), 0 < b ∧ 0 ≤ ∑ t, a t ∧
      (∑ t, a t) ≤ M*K ∧ b * log Λ * (M+1) ≤ e^2 ∧
      Resampling p (fun y => f (mix S y x)) univ b a

theorem Concentrates.tail {f : (∀ t, Q t) → ℝ} {K : ℝ} (h : Concentrates p f Λ e K)
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Rates Λ e c A B) (two : 2 ≤ K) :
    prob p (fun x => c*e*(K-1) ≤ |f x|) ≤ 2 * Λ^(-(c^2*K/32)) := by
  obtain ⟨S, h⟩ := h
  apply conditionOn hp S
  intro x
  obtain ⟨av,b,M,a,bp,an,amt,bd,cap⟩ := h x
  have zp : 0 < c*e*(K-1) := mul_pos (mul_pos r.cp r.ep) (by linarith)
  have tail := Resampling.concentration hp cap bp zp an
  simp only [av, sub_zero] at tail
  refine tail.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Real.rpow_def_of_pos r.lp, mul_neg, Real.exp_le_exp]
  exact neg_le_neg (exponent_bound (zero_lt_one.trans_le r.big) r.ep r.cp r.small
    bp an two amt bd rfl)

/-- A coordinate-additive family together with the list of input variables
inspected at each coordinate. -/
structure AdditiveTest (Q : T → Type) (I : Type) where
  piece : (∀ t, Q t) → I → ℝ → ℝ
  vars : I → Finset T
  zero : ∀ x i, piece x i 0 = 0
  reads : ∀ i a, Reads (vars i) (fun x => piece x i a)

namespace AdditiveTest
variable (Z : AdditiveTest Q I)

def used (u : I → ℝ) := (support u).biUnion Z.vars
def positions (t : T) := univ.filter fun i => t ∈ Z.vars i

def score (u : I → ℝ) (x : ∀ t, Q t) := ∑ i, Z.piece x i (u i)

def price (Λ B : ℝ) (t : T) := ((Z.positions t).card : ℝ) * Λ^(-B)

theorem depends (D : Model I) (α : ℝ) (u) :
    Depends (Z.used u) (D.failure Z.piece α u) := by
  exact D.failure_depends Z.piece Z.vars Z.zero Z.reads α u

theorem pays {u : I → ℝ} (tri : ∀ i, ternary (u i)) (hn : ∀ t, 0 ≤ η t)
    (inc : ∀ i, 2 * (∑ t ∈ Z.vars i, η t) ≤ P.μ i) :
    2 * (∑ t ∈ Z.used u, η t) ≤ P.weight u := by
  exact support_penalty Z.vars tri hn inc

theorem guarantee (hp : ∀ t, p t ∈ laws (Q t)) (r : Rates Λ e c A B)
    (g : Smooth P R) (low : ∀ i, Λ^(-A) ≤ P.μ i) (hn : ∀ t, 0 ≤ η t)
    (inc : ∀ i, 2 * (∑ t ∈ Z.vars i, η t) ≤ P.μ i)
    (test : ∀ D, Fitted P R D → ∀ u ∈ D.patterns,
      Concentrates p (Z.score u) Λ e (D.Q u)) :
    Guaranteed p η (Z.price Λ B)
      (fun x => ∀ F, Orientation.Binary F → |Z.score (P.grad F) x| ≤ c*e*allowance P R F) := by
  rcases isEmpty_or_nonempty I with emp | existsI
  · refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,
      fun b => b.elim,fun b => b.elim,?_,?_⟩
    · intro t
      simp [price,positions]
    · intro x _ F _
      simpa [score] using mul_nonneg (mul_pos r.cp r.ep).le (allowance_nonneg P R F)
  obtain ⟨i⟩ := existsI
  have dp := rpow_pos_of_pos r.lp (-A)
  obtain ⟨D,_,δ,_,fit⟩ := fittedModel P R g i dp low (le_refl 2)
  have touch : ∀ u ∈ D.patterns, ∀ t ∈ Z.used u, ∃ i ∈ Z.positions t, u i ≠ 0 := by
    intro u _ t ht
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp ht
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hj).2⟩
  have pay (u) (hu : u ∈ D.patterns) : 2 * (∑ t ∈ Z.used u, η t) ≤ D.Q u :=
    (Z.pays ((D.member u).mp hu).1 hn inc).trans (fit.mass u)
  have tail (u) (hu : u ∈ D.patterns) :
      prob p (D.failure Z.piece (c*e) u) ≤ 2 * Λ^(-(c^2*D.Q u/32)) :=
    (test D fit u hu).tail hp r (hard_two hu)
  have cert := patternsGuarantee D hp η r fit.scale δ.ge Z.piece Z.zero
    Z.used Z.positions (Z.depends D (c*e)) touch pay tail
  refine cert.weaken (fun _ => le_rfl) ?_
  intro x ok F bin
  exact (ok (P.grad F) (Test.ternary_grad P bin)).trans
    (mul_le_mul_of_nonneg_left (fit.gradient F) (mul_pos r.cp r.ep).le)

end AdditiveTest
end VTHam.Layers
end

/-!
# A4. Testing a centered middle coefficient after exposing the endpoints

Only the middle variables of an individual coordinate enter the
resampling estimate. The full dependence set, including all endpoint
variables, is counted for the local lemma.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73
open VT73.Eight.Pattern VT73.Eight.Pattern.Model
open VT73.Simplified VT73.Selection VT73.Sample
open VT73.Nine

namespace VTHam.Layers

variable {T I V : Type} [Fintype I] [Fintype T] [Fintype V]
    {Q : T → Type} [∀ t, Fintype (Q t)]

structure Middle (Q : T → Type) (I : Type) where
  free : Finset T
  used : I → Finset T
  need : I → Finset T
  inner : ∀ i, used i ⊆ free
  outer : ∀ i, Disjoint (need i) free
  size : ∀ i, (used i).card ≤ 2
  mark : I → (∀ t, Q t) → ℝ
  range : ∀ i x, |mark i x| ≤ 1
  localMark : ∀ i, Reads (used i) (mark i)
  allow : I → (∀ t, Q t) → Prop
  localAllow : ∀ i, Depends (need i) (allow i)

namespace Middle

variable (M : Middle Q I) (P : Pairs I V) (p : (t : T) → Q t → ℝ)
  (ψ : ℝ → ℝ) (form : Dominated ψ)

/-- The ternary value is inserted through ψ, usually its positive part. -/
def part (x : ∀ t, Q t) (i : I) (s : ℝ) :=
  if M.allow i x then P.μ i * ψ s * (M.mark i x - E p (M.mark i)) else 0

def test (form : Dominated ψ) : AdditiveTest Q I where
  piece := M.part P p ψ
  vars i := M.used i ∪ M.need i
  zero x i := by simp [part,form.zero]
  reads i s x y same := by
    have a := M.localAllow i x y (fun t h => same t (mem_union_right _ h))
    have b := M.localMark i x y (fun t h => same t (mem_union_left _ h))
    simp only [part,a,b]

lemma conditioned (x y : ∀ t, Q t) (i) (s) :
    M.part P p ψ (mix M.free y x) i s =
      if M.allow i x then P.μ i * ψ s * (M.mark i y - E p (M.mark i)) else 0 := by
  have ha := M.localAllow i (mix M.free y x) x fun t h => by
    have z : t ∉ M.free := disjoint_left.mp (M.outer i) h
    simp [mix,z]
  have hm := M.localMark i (mix M.free y x) y fun t h => by
    simp [mix,M.inner i h]
  simp only [part,ha,hm]

lemma zeroMean (hp : ∀ t, p t ∈ laws (Q t)) (u : I → ℝ) (x : ∀ t, Q t) :
    E p (fun y => (M.test P p ψ form).score u (mix M.free y x)) = 0 := by
  unfold AdditiveTest.score
  rw [E_sum]
  refine sum_eq_zero fun i _ => ?_
  change E p (fun y => M.part P p ψ (mix M.free y x) i (u i)) = 0
  by_cases ok : M.allow i x
  · simp only [conditioned,if_pos ok]
    rw [E_mul,E_sub,E_const hp,sub_self,mul_zero]
  · simp only [conditioned,if_neg ok,E_const hp]

def incident (t : T) := univ.filter fun i => t ∈ M.used i

def fees (u : I → ℝ) (t : T) := ∑ i ∈ M.incident t, 2*P.μ i*(u i)^2

lemma fees_nn (u : I → ℝ) (t) : 0 ≤ M.fees P u t :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (P.nn i)) (sq_nonneg _)

lemma fees_total (u : I → ℝ) : ∑ t, M.fees P u t ≤ 4*P.weight u := by
  simp only [fees,incident,sum_filter]
  rw [sum_comm, Pairs.weight, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have m : ((M.used i).card:ℝ) ≤ 2 := by exact_mod_cast M.size i
  linarith only [mul_le_mul_of_nonneg_right m (mul_nonneg (P.nn i) (sq_nonneg (u i)))]

lemma fees_load {u : I → ℝ} (tri : ∀ i, ternary (u i)) (t : T) :
    M.fees P u t ≤ 2 * ∑ i ∈ M.incident t, P.μ i := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have cap : (u i)^2 ≤ 1 := by rcases tri i with a|a|a <;> norm_num [a]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (P.nn _)) cap

include form in
lemma one_change {u : I → ℝ} (tri : ∀ i, ternary (u i))
    (t : T) (x y z v : ∀ t, Q t) :
    |(M.test P p ψ form).score u (mix M.free (mix {t} y v) x) -
      (M.test P p ψ form).score u (mix M.free (mix {t} z v) x)| ≤ M.fees P u t := by
  unfold AdditiveTest.score
  rw [← sum_sub_distrib,fees,incident,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  change |M.part P p ψ (mix M.free (mix {t} y v) x) i (u i) -
    M.part P p ψ (mix M.free (mix {t} z v) x) i (u i)| ≤ _
  rw [conditioned,conditioned]
  by_cases hit : t ∈ M.used i
  · rw [if_pos hit]
    by_cases a : M.allow i x
    · rw [if_pos a,if_pos a,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_mul,
        abs_of_nonneg (P.nn _)]
      have small : |ψ (u i)| ≤ (u i)^2 := (form _ (tri i)).trans_eq (by
        rcases tri i with eq|eq|eq <;> norm_num [eq])
      have bound : |M.mark i (mix {t} y v) - M.mark i (mix {t} z v)| ≤ 2 := by
        linarith only [abs_sub (M.mark i (mix {t} y v)) (M.mark i (mix {t} z v)), M.range i (mix {t} y v),
          M.range i (mix {t} z v)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left small (P.nn i))
        bound (abs_nonneg _) (mul_nonneg (P.nn _) (sq_nonneg _))).trans_eq ?_
      ring
    · rw [if_neg a,if_neg a,sub_zero,abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (P.nn _)) (sq_nonneg _)
  · have same := M.localMark i (mix {t} y v) (mix {t} z v) fun j hj => by
      have n : j ≠ t := fun e => hit (e ▸ hj)
      simp [mix,n]
    rw [same,sub_self,abs_zero,if_neg hit]

variable {Λ e b : ℝ}

theorem concentrates (hp : ∀ t, p t ∈ laws (Q t)) (bp : 0 < b)
    (load : ∀ t, 2 * (∑ i ∈ M.incident t, P.μ i) ≤ b)
    (room : b * log Λ * (4+1) ≤ e^2)
    {R : Weight V} (D : Model I) (fit : Fitted P R D) (u) (hu : u ∈ D.patterns) :
    Concentrates p ((M.test P p ψ form).score u) Λ e (D.Q u) := by
  have tri := ((D.member u).mp hu).1
  have total := (M.fees_total P u).trans (mul_le_mul_of_nonneg_left (fit.mass u) (by norm_num))
  refine ⟨M.free,fun x => ⟨M.zeroMean P p ψ form hp u x, b, 4, M.fees P u, bp,
    sum_nonneg (fun t _ => M.fees_nn P u t), total, room, ?_⟩⟩
  intro t _ v
  have inc (y z) := M.one_change P p ψ form tri t x y z v
  refine ⟨fun y z => (inc y z).trans ((M.fees_load P tri t).trans (load t)),?_⟩
  exact (E_le hp (fun y => (E_le hp (inc y)).trans_eq (E_const hp _))).trans_eq (E_const hp _)

end Middle
end VTHam.Layers
end

/-!
# A2–A4. A common scale for the permutation tests

The bound on the maximum resampling cost can carry any fixed constant.
The threshold is chosen uniformly in the numbers of vertices and tests.
-/

noncomputable section
open Finset Real Filter
open scoped Classical
open VT73
open VT73.Eight.Pattern VT73.Eight.Pattern.Model
open VT73.Simplified VT73.Selection VT73.Sample
open VT73.Nine

namespace VTHam.Layers.Sampling

variable {k L : ℝ}

structure ReadyFor (L k : ℝ) : Prop extends Ready k where
  positive : 0 < L
  more : coefficient * ((5*L+1)*accuracy k) ≤ quarter k

lemma eventually_readyFor (hp : 0 < L) : ∀ᶠ k : ℝ in atTop, ReadyFor L k := by
  have grow : Tendsto (fun k : ℝ => √(√k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ready,
    grow.eventually (eventually_ge_atTop (4*(coefficient*(5*L+1))^2))]
    with k r room
  refine ⟨r,hp,?_⟩
  have kp := r.pos
  let q := √(√k)
  let c := coefficient*(5*L+1)
  have cp : 0 < c := by unfold c; have := coefficient_pos; positivity
  have qp : 0 < q := by unfold q; positivity
  have power : q^4 = k := by
    unfold q
    rw [show (4:ℕ) = 2*2 by decide, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt kp.le]
  have cap : log k ≤ 4*q := by
    have eq := Real.log_pow q 4
    rw [power] at eq
    norm_num at eq
    linarith only [eq, Real.log_le_sub_one_of_pos qp]
  change 4*c^2 ≤ q at room
  have key : c^2*log k ≤ q^2 := by
    linarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg c),
      mul_le_mul_of_nonneg_right room qp.le]
  have sqle : log k/k ≤ (1/(c*q))^2 := by
    rw [← power] at key ⊢
    field_simp
    <;> linarith only [key]
  have root := Real.sqrt_le_sqrt sqle
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1/(c*q))] at root
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left root cp.le).trans_eq ?_
  change c * (1/(c*q)) = 1/q
  field_simp

namespace ReadyFor

lemma rates (r : ReadyFor L k) : Rates k ((5*L+1) * accuracy k) coefficient 32 640 := by
  have kp := r.toReady.pos
  have lp := r.toReady.logpos
  have hp := r.positive
  have old := r.toReady.rates
  exact ⟨kp,r.logbig,by unfold accuracy; positivity,coefficient_pos,
    r.more.trans (quarter_small r.toReady.one),old.b,old.large,old.budget⟩

lemma budget (r : ReadyFor L k) :
    L/k * log k * (4+1) ≤ ((5*L+1) * accuracy k)^2 := by
  have kp := r.toReady.pos
  have lp := r.toReady.logpos
  have hp := r.positive
  rw [mul_pow,accuracy,Real.sq_sqrt (by positivity)]
  have le : 5*L ≤ (5*L+1)^2 := by nlinarith only [hp,sq_nonneg L]
  have h := mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ log k/k)
  exact (show L/k*log k*(4+1) = 5*L*(log k/k) by ring).trans_le h

end ReadyFor

lemma cheap_reads (r : Ready k) (n : ℕ) (few : (n:ℝ) ≤ k^32) :
    2*((n:ℝ)*slack k) ≤ 1/k^32 := by
  have kp := r.pos
  have sn := r.slack_bound.1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right few sn.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have cmp : 2*k^64 ≤ k^320 :=
    (mul_le_mul_of_nonneg_right (by linarith only [r.big] : 2 ≤ k) (by positivity)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ r.one (by decide))
  unfold slack
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_assoc, ← pow_add]
  exact cmp

end VTHam.Layers.Sampling

namespace VTHam.Layers.Middle
open Sampling

variable {T I V : Type} [Fintype I] [Fintype T] [Fintype V]
    {Q : T → Type} [∀ t, Fintype (Q t)] {P : Pairs I V} {R : Weight V} {L k : ℝ}

/-- The condition on `used ∪ need` counts both classes of inputs. -/
theorem guarantee (M : Middle Q I) (p : (t : T) → Q t → ℝ)
    (hp : ∀ t, p t ∈ laws (Q t)) (ψ : ℝ → ℝ) (form : Dominated ψ)
    (r : ReadyFor L k) (smooth : Smooth P R) (floor : ∀ i, 1/k^32 ≤ P.μ i)
    (few : ∀ i, ((M.used i ∪ M.need i).card:ℝ) ≤ k^32)
    (load : ∀ t, 2 * (∑ i ∈ M.incident t, P.μ i) ≤ L/k) :
    Guaranteed p (fun _ => slack k) ((M.test P p ψ form).price k 640)
      (fun x => ∀ F, Orientation.Binary F →
        |(M.test P p ψ form).score (P.grad F) x| ≤ quarter k * allowance P R F) := by
  have kp := r.toReady.pos
  have lp := r.positive
  have g := (M.test P p ψ form).guarantee hp r.rates smooth
    (fun i => r.toReady.floor.le.trans (floor i)) (η := fun _ => slack k)
    (fun _ => r.toReady.slack_bound.1.le)
    (fun i => by
      rw [sum_const,nsmul_eq_mul]
      exact (cheap_reads r.toReady _ (few i)).trans (floor i))
    (fun D fit u hu => M.concentrates P p ψ form hp (by positivity) load r.budget D fit u hu)
  exact g.weaken (fun _ => le_rfl) fun x ok F bin =>
    (ok F bin).trans (mul_le_mul_of_nonneg_right r.more (allowance_nonneg P R F))

end VTHam.Layers.Middle
end
end

section
/-!
# A3. A single round of independent thinning

Edges have permanent indices and orientations. We record both the signed
and absolute cut errors, and keep the numerical local lemma budget so the
last round can also exclude short returns.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Nine
open VT73.Orientation VT73.Eight.Pattern

namespace VTHam.Layers.Sampling

variable {I V : Type} [Fintype I] [Fintype V]

/-- The orientation can have repeated endpoints or isolated vertices. -/
structure Frame (V I : Type) [Fintype V] where
  edges : Orientation V I
  P : Weight V
  R : Weight V
  τ : ℝ
  pos : 0 < τ
  smooth : ∀ i f, (R.avg f (edges.tail i) - R.avg f (edges.head i))^2 ≤ τ * P.energy f

def normalized (k : ℝ) (x : I → Bool) : I → ℝ :=
  fun i => Interface.kept x i / k

lemma normalized_cases (k : ℝ) (x : I → Bool) (i : I) :
    normalized k x i = 0 ∨ normalized k x i = 1/k := by
  rcases Interface.is_binary x i with h|h <;> simp [normalized,h]

namespace Frame

variable (D : Frame V I)

def ends : Finset V := (univ.image D.edges.tail) ∪ (univ.image D.edges.head)

def defect (F : V → ℝ) :=
  32 * (D.τ * D.P.energy F + ∑ v ∈ D.ends, (F v - D.R.avg F v)^2)

def grade (w : I → ℝ) (F : V → ℝ) := D.edges.energy w F + D.defect F

def deviation (w v : I → ℝ) (ψ : ℝ → ℝ) (F : V → ℝ) :=
  ∑ i, (v i - w i) * ψ (D.edges.grad F i)

def Controls (w v : I → ℝ) (δ : ℝ) : Prop :=
  ∀ F, Binary F → ∀ ψ : ℝ → ℝ, ψ = id ∨ ψ = abs →
    |D.deviation w v ψ F| ≤ δ * D.grade w F

lemma defect_nonneg (F : V → ℝ) : 0 ≤ D.defect F :=
  mul_nonneg (by norm_num) (add_nonneg (mul_nonneg D.pos.le (D.P.energy_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _))

lemma grade_nonneg {w : I → ℝ} (h : ∀ i, 0 ≤ w i) (F : V → ℝ) :
    0 ≤ D.grade w F :=
  add_nonneg (sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)) (D.defect_nonneg F)

lemma abs_grad {F : V → ℝ} (bin : Binary F) (i : I) :
    |D.edges.grad F i| = (D.edges.grad F i)^2 := by
  rcases bin (D.edges.head i) with h|h <;>
    rcases bin (D.edges.tail i) with t|t <;> norm_num [Orientation.grad,h,t]

lemma absolute {F : V → ℝ} (bin : Binary F) (w v : I → ℝ) :
    D.deviation w v abs F = D.edges.energy v F - D.edges.energy w F := by
  unfold deviation Orientation.energy
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [D.abs_grad bin i, sub_mul]

lemma compose (w v u : I → ℝ) {α β δ : ℝ} (wn : ∀ i, 0 ≤ w i)
    (bn : 0 ≤ β) (step : α + β * (1+α) ≤ δ)
    (first : D.Controls w v α) (next : D.Controls v u β) :
    D.Controls w u δ := by
  intro F bin ψ hp
  have rise : D.grade v F ≤ (1+α)*D.grade w F := by
    have le := (abs_le.mp (first F bin abs (Or.inr rfl))).2
    rw [D.absolute bin] at le
    unfold grade at *
    linarith only [le]
  have eq : D.deviation w u ψ F = D.deviation w v ψ F + D.deviation v u ψ F := by
    unfold deviation
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add (first F bin ψ hp) (next F bin ψ hp)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left rise bn,
    mul_le_mul_of_nonneg_right step (D.grade_nonneg wn F)]

variable {k : ℝ}

def pairs (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (small : ∀ i, w i ≤ 1) : Pairs I V :=
  ⟨D.P, D.edges.tail, D.edges.head, w, D.τ, D.pos, nn, small⟩

lemma observation (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (small : ∀ i, w i ≤ 1)
    (kp : 0 < k) (x : I → Bool) (ψ : ℝ → ℝ) (F : V → ℝ) :
    (Interface.experiment I k kp).deviation (Interface.draw w k)
      (D.pairs w nn small) ψ x F =
      D.deviation w (normalized k x) ψ F := by
  unfold Test.deviation deviation
  refine sum_congr rfl fun i _ => ?_
  rw [Interface.observation]
  change 1/k * (Interface.kept x i - k * w i) * ψ (D.edges.grad F i) =
    (Interface.kept x i / k - w i) * ψ (D.edges.grad F i)
  field_simp
  <;> ring

theorem batch (r : Ready k) (w : I → ℝ)
    (lo : ∀ i, 1/k^32 ≤ w i) (hi : ∀ i, k*w i ≤ 1) :
    Guaranteed (Interface.draw w k) (fun _ => slack k) (fun _ => pay k)
      (fun x => D.Controls w (normalized k x) (quarter k / 4)) := by
  have kp := r.pos
  have nn (i) : 0 ≤ w i := (by positivity : (0:ℝ) ≤ 1/k^32).trans (lo i)
  have small (i) : w i ≤ 1 :=
    (le_mul_of_one_le_left (nn i) r.one).trans (hi i)
  let C := D.pairs w nn small
  have h : Smooth C D.R := D.smooth
  have valid : Sample.Draw.Valid (fun i => k * w i) :=
    fun i => ⟨mul_nonneg kp.le (nn i), hi i⟩
  have inputs := Interface.trial_inputs C kp (η := fun _ => slack k)
    (fun _ => r.slack_bound.1.le) (fun i => r.light.trans (lo i)) r.scale
  have a := signedAndAbsolute inputs (Sample.Draw.law valid) r.rates h
    (fun i => r.floor.le.trans (lo i))
  refine a.weaken ?_ ?_
  · intro i
    rw [Interface.trial_price]
    exact r.price.le
  intro x ok F bin ψ choice
  have test : Cut (Interface.experiment I k kp) (Interface.draw w k) C D.R
      ψ (coefficient * accuracy k) x := by
    rcases choice with rfl|rfl
    · exact ok.1
    · exact ok.2
  have bound := test F bin
  rw [D.observation w nn small kp] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right r.room (D.grade_nonneg nn F))

theorem sample (r : Ready k) (w : I → ℝ)
    (lo : ∀ i, 1/k^32 ≤ w i) (hi : ∀ i, k*w i ≤ 1) :
    ∃ x : I → Bool, D.Controls w (normalized k x) (quarter k / 4) := by
  have kp := r.pos
  have valid : Sample.Draw.Valid (fun i => k * w i) := fun i =>
    ⟨mul_nonneg kp.le ((by positivity : (0:ℝ) ≤ 1/k^32).trans (lo i)), hi i⟩
  obtain ⟨x,_,ok⟩ := chooseGuaranteed (D.batch r w lo hi) (Sample.Draw.law valid)
    (fun _ => r.slack_bound.2) (fun _ => by linarith only [r.pay_bound,r.slack_bound.1])
  exact ⟨x,ok⟩

end Frame
end VTHam.Layers.Sampling
end
end

section
/-!
# A4–A5. From the expected two-point law to estimates on a receiver

The error from frozen points is charged once, through a single common
reference bit. Both endpoints of an ordered edge are counted.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Ten.Shortcuts

namespace VTHam.Layers.Scores
open Extension

variable {V : Type} [Fintype V] {P : Weight V}
  {B C U D : Finset V} {x y σ : V → ℝ} {z A p b c q e : ℝ} {M : V → V → ℝ}

def hit (B C : Finset V) (v w : V) := sel B v * sel C w

def dis (y : V → ℝ) (v w : V) := K (y v) (y w)

lemma acc (P : Weight V) (B C : Finset V) (y : V → ℝ) :
    toll P (hit B C) (dis y) = mixed P B C y := by
  rw [mixed,integral,← sum_sel]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_sel C,Finset.mul_sum]
  exact sum_congr rfl fun w _ => by unfold hit dis; ring

lemma change (P : Weight V) (B C : Finset V) (M : V → V → ℝ) (y : V → ℝ) :
    toll P (fun v w => hit B C v w - M v w) (dis y) =
      mixed P B C y - toll P M (dis y) := by
  rw [← acc]
  simp only [toll,mul_sub,sub_mul,sum_sub_distrib]

lemma K_diff (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (v w : V) :
    |y v - y w| ≤ dis y v w := by
  have a := mul_nonneg (unit v).1 (sub_nonneg.mpr (unit w).2)
  have b := mul_nonneg (unit w).1 (sub_nonneg.mpr (unit v).2)
  rw [dis,K,abs_le]
  constructor <;> linarith only [a,b]

lemma K_bound (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (bit : z = 0 ∨ z = 1)
    (close : ∀ v, |y v-z| ≤ e) (v w : V) : dis y v w ≤ 2*e := by
  have h := K_close (unit v) (unit w) bit bit
  rw [sub_self,abs_zero,abs_sub_comm z,abs_sub_comm z] at h
  unfold dis
  linarith only [h,close v,close w]

lemma upper (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1)
    (cap : ∀ v w, 0 < P.w v w → M v w ≤ 2*q)
    (test : |toll P (fun v w => hit B C v w - M v w) (dis y)| ≤ q*(A/1000)) :
    mixed P B C y ≤ q*(2*mixed P univ univ y + A/1000) := by
  rw [change] at test
  have h : toll P M (dis y) ≤ 2*q*mixed P univ univ y := by
    unfold toll mixed integral
    rw [Finset.mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun w _ => ?_
    rcases (P.nn v w).eq_or_lt with a|a
    · simp [← a]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap v w a) a.le)
      (K_nn (unit v) (unit w))).trans_eq (by ring)
  linarith only [h,(abs_le.mp test).2]

def incident (D : Finset V) (v w : V) := sel D v + sel D w

lemma mass (P : Weight V) (D : Finset V) :
    (∑ v, ∑ w, P.w v w * incident D v w) = 2 * (D.card:ℝ) := by
  have n := sum_sel D (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at n
  simp only [incident,mul_add,sum_add_distrib,sum_left P,sum_right P,n]
  ring

structure Bias (P : Weight V) (M : V → V → ℝ) (D : Finset V) (p : ℝ) : Prop where
  low : ∀ v w, 0 < P.w v w → p^2 - M v w ≤ p^2 * incident D v w
  high : ∀ v w, 0 < P.w v w → M v w - p^2 ≤ p^2 / 1024

structure Accurate (D : Finset V) (y : V → ℝ) (z e A : ℝ) : Prop where
  unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1
  bit : z = 0 ∨ z = 1
  close : ∀ v, |y v-z| ≤ e
  nn : 0 ≤ e
  charge : (D.card:ℝ)*e ≤ A/65536

lemma incident_nn (D : Finset V) (v w : V) : 0 ≤ incident D v w := by
  unfold incident
  exact (sel_nn D v).trans (le_add_of_nonneg_right (sel_nn D w))

lemma Accurate.cost (h : Accurate D y z e A) (P : Weight V) (p : ℝ) :
    (∑ v, ∑ w, P.w v w * (p^2*incident D v w) * dis y v w) ≤ p^2*(A/16384) := by
  have le := mul_le_mul_of_nonneg_left h.charge (sq_nonneg p)
  rw [show p^2 * (A/16384) = 4 * (p^2 * (A/65536)) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by norm_num))
  rw [show 4 * (p^2 * ((D.card:ℝ)*e)) = 2*e*(p^2*(2*(D.card:ℝ))) by ring,← mass P D]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  exact (mul_le_mul_of_nonneg_left (K_bound h.unit h.bit h.close v w)
    (mul_nonneg (P.nn v w) (mul_nonneg (sq_nonneg p) (incident_nn D v w)))).trans_eq (by ring)

theorem lower (h : Accurate D y z e A) (bias : Bias P M D p)
    (test : |toll P (fun v w => hit U U v w - M v w) (dis y)| ≤ p^2*(A/16384)) :
    p^2*(mixed P univ univ y - A/1000) ≤ mixed P U U y := by
  rw [change] at test
  have loss : p^2*mixed P univ univ y - toll P M (dis y) ≤ p^2*(A/16384) := by
    refine le_trans ?_ (h.cost P p)
    simp only [mixed, integral, toll,Finset.mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    rcases (P.nn v w).eq_or_lt with a|a
    · simp [← a]
    exact le_trans (le_of_eq (by unfold dis; ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bias.low v w a) a.le)
        (K_nn (h.unit v) (h.unit w)))
  linarith only [loss,(abs_le.mp test).1,abs_nonneg
    (mixed P U U y - toll P M (dis y)),(abs_le.mp test).2]

lemma signed_pair (s : Sides P σ) (U : Finset V) (pp : 0 < p) (y : V → ℝ) :
    toll P (fun v w => hit U U v w - p^2) (gradient σ y) =
      2*p*(weighted P σ U p y - p * signed σ univ y) := by
  change toll P (fun v w => both U v w - p^2) _ = _
  rw [signed_parts s (fun v w => by unfold both; rw [mul_comm (sel U v)])]
  simp only [← sum_mul,centered_row]
  rw [weighted,signed,← sum_sel U,mul_sub]
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  field_simp
  <;> ring

lemma Bias.abs (b : Bias P M D p) (v w : V) (a : 0 < P.w v w) :
    |M v w - p^2| ≤ p^2*incident D v w + p^2/1024 := by
  rw [abs_le]
  constructor
  · linarith only [b.low v w a,sq_nonneg p]
  linarith only [b.high v w a,mul_nonneg (sq_nonneg p) (incident_nn D v w)]

lemma signed_loss (h : Accurate D y z e A) (bias : Bias P M D p) (s : Sides P σ) :
    |toll P (fun v w => M v w - p^2) (gradient σ y)| ≤
      p^2*(A/16384) + p^2/1024 * mixed P univ univ y := by
  refine le_trans ?_ (add_le_add (h.cost P p) le_rfl)
  simp only [mixed,integral,toll,Finset.mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [gradient,abs_mul,abs_mul,abs_mul,s.abs,one_mul,abs_of_nonneg (P.nn _ _)]
  rcases (P.nn v w).eq_or_lt with a|a
  · simp [← a]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (bias.abs _ _ a) a.le)
    (K_diff h.unit v w) (abs_nonneg _) (by have := incident_nn D v w; positivity)).trans_eq ?_
  unfold dis
  ring

lemma signed_weighted (h : Accurate D y z e A) (bias : Bias P M D p)
    (s : Sides P σ) (pp : 0 < p)
    (test : |toll P (fun v w => hit U U v w - M v w) (gradient σ y)| ≤ p^2*(A/16384)) :
    |weighted P σ U p y - p*signed σ univ y| ≤
      p/4096 * A + p/1024 * mixed P univ univ y := by
  have loss := signed_loss h bias s
  have eq : toll P (fun v w => hit U U v w - p^2) (gradient σ y) =
      toll P (fun v w => hit U U v w - M v w) (gradient σ y) +
      toll P (fun v w => M v w - p^2) (gradient σ y) := by
    simp only [toll,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [signed_pair s U pp] at eq
  have le := (abs_add_le _ _).trans (add_le_add test loss)
  rw [← eq,abs_mul,abs_of_pos (by positivity : 0 < 2*p)] at le
  have cost : 0 ≤ mixed P univ univ y :=
    sum_nonneg fun v _ => sum_nonneg fun w _ =>
      mul_nonneg (P.nn v w) (K_nn (h.unit v) (h.unit w))
  have an : 0 ≤ A := by linarith only [h.charge,mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) h.nn]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*p)
  linarith only [le,mul_nonneg (sq_nonneg p) cost,mul_nonneg (sq_nonneg p) an]

/-- A fixed number of positions in each sign-class of an input gives
the cancellation with every function of its anchor. -/
def Centered (σ : V → ℝ) (U D : Finset V) (p : ℝ) (a : V → V) :=
  ∀ f : V → ℝ, ∑ v, σ v * (sel U v - p*(1 - sel D v)) * f (a v) = 0

def pivotScore (σ : V → ℝ) (U D : Finset V) (p : ℝ) (a : V → V) (y : V → ℝ) :=
  ∑ v, σ v * (sel U v - p*(1 - sel D v)) * (y v - y (a v))

lemma pivot_eq {a : V → V} (center : Centered σ U D p a) (bal : ∑ v ∈ D, σ v = 0)
    (y : V → ℝ) (z : ℝ) :
    signed σ U y - p * signed σ univ y =
      pivotScore σ U D p a y - p * (∑ v ∈ D, σ v * (y v - z)) := by
  have one : pivotScore σ U D p a y =
      ∑ v, σ v * (sel U v - p*(1 - sel D v)) * y v := by
    unfold pivotScore
    conv_lhs => arg 2; ext v; rw [mul_sub]
    rw [sum_sub_distrib,center y,sub_zero]
  have two : (∑ v ∈ D, σ v * (y v-z)) = ∑ v ∈ D, σ v * y v := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,bal,zero_mul,sub_zero]
  rw [one,two,signed,signed,← sum_sel U,← sum_sel D]
  simp only [Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma anchored {a : V → V} (h : Accurate D y z e A)
    (s : Sides P σ) (pp : 0 < p)
    (center : Centered σ U D p a) (bal : ∑ v ∈ D, σ v = 0)
    (test : |pivotScore σ U D p a y| ≤ p * (A/16384)) :
    |signed σ U y - p*signed σ univ y| ≤ p/4096 * A := by
  have b : |∑ v ∈ D, σ v * (y v - z)| ≤ A/65536 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h.charge)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun v _ => by rw [abs_mul,s.abs,one_mul]; exact h.close v
  rw [pivot_eq center bal y z]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos pp]
  have an : 0 ≤ A := by linarith only [h.charge,mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) h.nn]
  linarith only [test,mul_le_mul_of_nonneg_left b pp.le,mul_nonneg pp.le an]


section Calibration

variable {G : SimpleGraph V} {R : Weight V} {d : ℕ} {μ : ℝ}
  {L : V → V → ℝ} {a : V → V}

structure Margins (P : Weight V) (σ : V → ℝ) (U D : Finset V)
    (p : ℝ) (a : V → V) (M : V → V → ℝ) (y : V → ℝ) (A : ℝ) : Prop where
  bias : Bias P M D p
  center : Centered σ U D p a
  bal : ∑ v ∈ D, σ v = 0
  pairs : |toll P (fun v w => hit U U v w - M v w) (dis y)| ≤ p^2*(A/16384)
  signs : |toll P (fun v w => hit U U v w - M v w) (gradient σ y)| ≤ p^2*(A/16384)
  anchors : |pivotScore σ U D p a y| ≤ p*(A/16384)

lemma accurate (sm : Smoothing G R P (d:ℝ) μ) (conn : G.Connected)
    (reg : Regular G d) (l : Extension.Local L U R p) (bin : Binary x)
    (small : (D.card:ℝ)*(200000/(μ*d*p)) ≤ 1/65536)
    (ext : y = Extension.fraction L U x) :
    ∃ z e, Accurate D y z e (P.energy (extend U x y)) := by
  have pp := l.pos
  have dp := sm.uniform.pos
  have mp := sm.pos
  let F := extend U x y
  have f : Binary F := extend_binary bin
  have same (v) (hv : v ∈ U) : x v = F v := by simp [F,Extension.extend,hv]
  obtain ⟨b,bit,near⟩ := sm.commonBit conn reg f
  let E := P.energy F
  have en : 0 ≤ E := P.energy_nonneg F
  refine ⟨b,200000/(μ*d*p)*E,?_,bit,?_,by positivity,?_⟩
  · rw [ext]
    exact l.unit bin
  · intro v
    rw [ext]
    refine (l.bound f bit same v).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (near v)
      (by norm_num : (0:ℝ) ≤ 2)) pp.le).trans_eq ?_
    unfold E
    ring
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right small en).trans_eq (by unfold E F; ring)

theorem calibrate (sm : Smoothing G R P (d:ℝ) μ) (conn : G.Connected)
    (reg : Regular G d) (l : Extension.Local L U R p) (bin : Binary x)
    (small : (D.card:ℝ)*(200000/(μ*d*p)) ≤ 1/65536)
    (ext : y = Extension.fraction L U x) (side : Sides P σ)
    (M : Margins P σ U D p a M y (P.energy (extend U x y)))
    (cap : p ≤ 1) (rows : ∀ v, P.mass v U ≤ 2*p) :
    ∃ e, Receiver P U x y p e ∧ Tested P σ U x y p := by
  obtain ⟨z,b,h⟩ := accurate sm conn reg l bin small ext
  have pp := l.pos
  let E := variation P U U x / (2*p)
  have energy : variation P U U x = 2*p*E := by unfold E; field_simp
  refine ⟨E,⟨pp,cap,bin,h.unit,rows,energy,?_,lower h M.bias M.pairs⟩,
    anchored h side pp M.center M.bal M.anchors,signed_weighted h M.bias side pp M.signs⟩
  rw [ext]
  exact l.close sm.lower energy

end Calibration

end VTHam.Layers.Scores
end
end

section
/-!
# A4. Three-step tuples grouped by their endpoint colours

The outer steps use R. The middle pair is charged to P. Conditioning on
this pair separates the two endpoint choices.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation VT73.Sample
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts

namespace VTHam.Layers.Triples

variable {V I : Type} [Fintype V] {Q : I → Type}
  {m : ℕ} {B : ℝ} {R P : Weight V}

/-- B is fixed before the degree grows. -/
structure Data (Q : I → Type) (m : ℕ) (R P : Weight V) (B : ℝ) where
  H : V → V → ℝ
  one : 1 ≤ B
  nn : ∀ v w, 0 ≤ H v w
  row : ∀ v, ∑ w, H v w ≤ B
  col : ∀ w, ∑ v, H v w ≤ B
  cost : ∀ F, Binary F → ∑ v, ∑ w, H v w * gap F v w ≤ B * P.energy F
  compare : ∀ F, R.energy F ≤ 2*P.energy F
  key : V → I
  size : ∀ i, ((fiber key i).card:ℝ) ≤ B
  color : I → Fin m
  colors : Coloring R key color
  obs : V → V → (∀ i, Q i) → ℝ
  range : ∀ v w s, |obs v w s| ≤ 1
  local_obs : ∀ v w, Reads {key v,key w} (obs v w)
  take : V → V → (∀ i, Q i) → Prop
  local_take : ∀ x y, VT73.Selection.Depends {key x,key y} (take x y)

namespace Data

abbrev Quad (V : Type) := (V × V) × V × V
variable (S : Data Q m R P B)

include S in
lemma pos : 0 < B := zero_lt_one.trans_le S.one

def hue (x : V) := S.color (S.key x)
def weight (a : Quad V) := S.H a.1.1 a.1.2 * (R.w a.1.1 a.2.1 * R.w a.1.2 a.2.2)
def pair (a : Quad V) := (S.hue a.2.1,S.hue a.2.2)
def clean (a : Quad V) := 
  (S.hue a.2.1 ≠ S.hue a.1.1 ∧ S.hue a.2.1 ≠ S.hue a.1.2) ∧
  (S.hue a.2.2 ≠ S.hue a.1.1 ∧ S.hue a.2.2 ≠ S.hue a.1.2)
def group (g : Nine.Colors.Groups m) :=
  univ.filter fun a => S.pair a = g ∧ 0 < S.weight a ∧ S.clean a
abbrev Index (g : Nine.Colors.Groups m) := ↥(S.group g)
def wt (g : Nine.Colors.Groups m) (a : S.Index g) := S.weight a.val
variable {S} {g : Nine.Colors.Groups m}
lemma info (a : S.Index g) : S.pair a.val = g ∧ 0 < S.weight a.val ∧ S.clean a.val := by
  obtain ⟨_,q⟩ := mem_filter.mp a.property
  exact q

lemma weight_nn (S : Data Q m R P B) (a : Quad V) : 0 ≤ S.weight a := by
  have h := S.nn a.1.1 a.1.2
  have x := R.nn a.1.1 a.2.1
  have y := R.nn a.1.2 a.2.2
  unfold weight
  positivity

variable (S)

lemma regroup (f : Quad V → ℝ) :
    (∑ g, ∑ a : S.Index g, S.wt g a * f a.val) =
    ∑ a, if S.clean a then S.weight a * f a else 0 := by
  let T := univ.filter fun a => 0 < S.weight a ∧ S.clean a
  let h (a : Quad V) := S.weight a * f a
  have fiber_eq (g : Nine.Colors.Groups m) : S.group g = T.filter (fun a => S.pair a = g) := by
    ext a
    simp only [group,T,mem_filter,mem_univ,true_and,and_comm]
  have q (g) : (∑ a : S.Index g, S.wt g a * f a.val) =
      ∑ a ∈ T with S.pair a = g, h a :=
    (sum_attach (S.group g) h).trans (congrArg (fun A => ∑ a ∈ A, h a) (fiber_eq g))
  simp_rw [q]
  rw [sum_fiberwise]
  unfold T
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rcases (S.weight_nn a).eq_or_lt with e|e
  · simp [h,← e]
  · simp [h,e]

private def oneColor (x : V) (c : Fin m) (v : V) :=
  if S.hue v = c then R.w x v else 0

lemma rectangle (g : Nine.Colors.Groups m) (x y : V) :
    (∑ a, ∑ b, if (S.hue a,S.hue b) = g then R.w x a * R.w y b else 0)
      ≤ (2/(m:ℝ))^2 := by
  obtain ⟨c,d⟩ := g
  have fact (a b) : (if (S.hue a,S.hue b) = (c,d) then R.w x a * R.w y b else 0) =
      S.oneColor x c a * S.oneColor y d b := by
    by_cases e : S.hue a = c <;> simp [oneColor,e,mul_ite]
  have nn : 0 ≤ ∑ b, S.oneColor y d b := by
    refine sum_nonneg fun b _ => ?_
    exact ite_nonneg (R.nn _ _) le_rfl
  simp only [fact,← mul_sum,← sum_mul,sq]
  have bound (v : V) (e : Fin m) : (∑ a, S.oneColor v e a) ≤ 2 / (m:ℝ) := by
    have h := S.colors v e
    rw [Fintype.card_fin] at h
    refine le_trans (sum_le_sum ?_) h
    intro a _
    by_cases t : S.color (S.key a) = e <;> simp [oneColor,hue,t]
  exact mul_le_mul (bound x c) (bound y d) nn (by positivity)

def charge (u : V → ℝ) := ∑ x, ∑ y, S.H x y * (u x + u y)

lemma charge_le (u : V → ℝ) (un : ∀ x, 0 ≤ u x) :
    S.charge u ≤ 2 * B * ∑ x, u x := by
  let deg (x : V) := (∑ y, S.H x y) + ∑ y, S.H y x
  have q : S.charge u = ∑ x, deg x * u x := by
    simp only [charge,deg,mul_add,add_mul,sum_add_distrib,sum_mul]
    exact congrArg (_ + ·) (sum_comm (f := fun x y => S.H x y * u y))
  rw [q,mul_sum]
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_right ((add_le_add (S.row x) (S.col x)).trans_eq
    (two_mul B).symm) (un x)

/-- First choose the middle pair, then expose the two independent outer steps. -/
private lemma expose (f : Quad V → ℝ) :
    ∑ a, S.weight a * f a =
      ∑ x, ∑ y, S.H x y * (∑ a, ∑ b, R.w x a * R.w y b * f ((x,y),(a,b))) := by
  unfold Quad at *
  simp only [Fintype.sum_prod_type,weight,mul_sum,mul_assoc]

lemma expanded_cost {f : V → ℝ} (bin : Binary f) :
    (∑ a : Quad V, S.weight a * gap f a.2.1 a.2.2) ≤ 9*B * P.energy f := by
  let c := localGap R univ f
  have nonneg : ∀ x, 0 ≤ c x :=
    fun x => sum_nonneg fun y _ => mul_nonneg (R.nn _ _) (gap_nn _ _ _)
  have total : ∑ x, c x = 2 * R.energy f := all_gap R bin
  have step (x y : V) :
      (∑ a, ∑ b, R.w x a * R.w y b * gap f a b) ≤ (c x + c y) + gap f x y := by
    have h := spread_bound R univ f x y
    rw [spread_slice] at h
    simpa only [Weight.mass,R.stochastic,one_mul,c,add_right_comm] using h
  rw [S.expose (fun a => gap f a.2.1 a.2.2)]
  have h := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (step x y) (S.nn x y)
  simp only [mul_add (S.H _ _) (c _ + c _) (gap _ _ _),sum_add_distrib] at h
  have h' := S.charge_le c nonneg
  rw [total] at h'
  refine h.trans ((add_le_add h' (S.cost f bin)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (S.compare f) S.pos.le]

variable [Fintype I]
def free (g : Nine.Colors.Groups m) :=
  univ.filter fun i => S.color i ≠ g.1 ∧ S.color i ≠ g.2

private lemma separated_keys (a : S.Index g) :
    ∀ i ∈ ({S.key a.val.1.1,S.key a.val.1.2} : Finset I),
      ∀ j ∈ ({S.key a.val.2.1,S.key a.val.2.2} : Finset I), S.color j ≠ S.color i := by
  have h := (info a).2.2
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  exact ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩

def scene (g : Nine.Colors.Groups m) : VTHam.Layers.Middle Q (S.Index g) where
  free := S.free g
  used a := {S.key a.val.1.1,S.key a.val.1.2}
  need a := {S.key a.val.2.1,S.key a.val.2.2}
  inner a i hi := by
    have h := S.separated_keys a i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (info a).1]
    exact ⟨(h _ (mem_insert_self _ _)).symm,
      (h _ (mem_insert_of_mem (mem_singleton_self _))).symm⟩
  outer a := by
    apply disjoint_left.mpr
    intro i hi h
    have z := (mem_filter.mp h).2
    rw [← (info a).1] at z
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact z.1 rfl
    · exact z.2 rfl
  size a := by simpa using card_insert_le (S.key a.val.1.1) ({S.key a.val.1.2} : Finset I)
  mark a := S.obs a.val.1.1 a.val.1.2
  range _ := S.range _ _
  localMark _ := S.local_obs _ _
  allow a := S.take a.val.2.1 a.val.2.2
  localAllow _ := S.local_take _ _

variable (g : Nine.Colors.Groups m)
def hit (i : I) := sel (fiber S.key i)
def uses (i : I) (a : Quad V) := S.hit i a.1.1 + S.hit i a.1.2

lemma hit_sum (i : I) : ∑ x, S.hit i x ≤ B := by
  have h := sum_sel (fiber S.key i) (fun _ => 1)
  simpa [hit] using h.le.trans (by simpa using S.size i)

lemma uses_nn (i : I) (a : Quad V) : 0 ≤ S.uses i a := by
  unfold uses hit
  exact add_nonneg (sel_nn _ _) (sel_nn _ _)

private lemma pair_hit (i : I) (x y : V) (h : i ∈ ({S.key x,S.key y} : Finset I)) :
    1 ≤ S.hit i x + S.hit i y := by
  have e (v : V) (hv : i = S.key v) : S.hit i v = 1 :=
    by simp [hit,sel,fiber,hv]
  rcases mem_insert.mp h with l|r
  · exact (e x l).ge.trans (le_add_of_nonneg_right (sel_nn _ _))
  exact (e y (mem_singleton.mp r)).ge.trans (le_add_of_nonneg_left (sel_nn _ _))

lemma use_one (i : I) (a : S.Index g) (h : i ∈ (S.scene g).used a) :
    1 ≤ S.uses i a.val := S.pair_hit i _ _ h

lemma middle_mass (i : I) :
    (∑ a : S.Index g, S.wt g a * S.uses i a.val) ≤
      (2 * B * B) * (2/(m:ℝ))^2 := by
  let F (a : Quad V) := if S.pair a = g then S.uses i a else 0
  have q : (∑ a : S.Index g, S.wt g a * S.uses i a.val) ≤ ∑ a, S.weight a * F a := by
    have t := sum_attach (S.group g) (fun a => S.weight a * S.uses i a)
    refine t.le.trans ?_
    refine le_trans (sum_le_sum (g := fun a => S.weight a * F a) ?_) ?_
    · intro a ha
      simp [F,(mem_filter.mp ha).2.1]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => ?_
    exact mul_nonneg (S.weight_nn a) (ite_nonneg (S.uses_nn _ _) le_rfl)
  have h (x y : V) :
      (∑ a, ∑ b, R.w x a * R.w y b * F ((x,y),(a,b))) ≤
        (S.hit i x + S.hit i y) * (2/(m:ℝ))^2 := by
    rw [mul_comm (S.hit i x + S.hit i y)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (S.rectangle g x y)
      (add_nonneg (sel_nn _ _) (sel_nn _ _)))
    simp only [sum_mul]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases test : (S.hue a,S.hue b) = g <;> simp [F,pair,test,uses]
  have u := S.charge_le (S.hit i) (fun x => sel_nn _ _)
  have v := u.trans (mul_le_mul_of_nonneg_left (S.hit_sum i) (by have := S.pos; positivity))
  rw [S.expose F] at q
  refine q.trans (le_trans ?_ (mul_le_mul_of_nonneg_right v (sq_nonneg _)))
  simp only [charge,sum_mul,mul_assoc (S.H _ _)]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (S.nn x y)

def allUses (i : I) (a : Quad V) :=
  S.uses i a + (S.hit i a.2.1 + S.hit i a.2.2)

lemma all_nn (i : I) (a : Quad V) : 0 ≤ S.allUses i a :=
  add_nonneg (S.uses_nn i a) (S.uses_nn i (a.2,a.1))

lemma touched (i : I) (a : S.Index g) (h : i ∈ (S.scene g).used a ∪ (S.scene g).need a) :
    1 ≤ S.allUses i a.val := by
  have hh {u v : V} (e : i ∈ ({S.key u,S.key v} : Finset I)) := S.pair_hit i u v e
  rcases mem_union.mp h with e|e
  · exact (S.use_one g i a e).trans (le_add_of_nonneg_right (S.uses_nn i (a.val.2,a.val.1)))
  exact (hh (u := a.val.2.1) (v := a.val.2.2) e).trans (le_add_of_nonneg_left (S.uses_nn i _))

lemma hit_avg (i : I) : ∑ x, R.avg (S.hit i) x ≤ B := by
  rw [R.avg_total]
  exact S.hit_sum i

lemma all_mass (i : I) : (∑ a, S.weight a * S.allUses i a) ≤ 4*(B*B) := by
  let u := S.hit i
  let d (x : V) := u x + R.avg u x
  have mean (x y : V) :
      (∑ a, ∑ b, R.w x a * R.w y b * S.allUses i ((x,y),(a,b))) = d x + d y := by
    have q := separated R univ x y u u (u x + u y)
    simp only [Weight.mass,R.stochastic,one_mul] at q
    have t (a b : V) : S.allUses i ((x,y),(a,b)) = u a + (u x + u y) + u b := by
      dsimp [allUses,uses,u]
      ring
    simp only [t,q,d,Weight.avg]
    ring
  have nn : ∀ x, 0 ≤ d x := fun x =>
    add_nonneg (sel_nn _ _) (sum_nonneg fun y _ => mul_nonneg (R.nn x y) (sel_nn _ _))
  have bound := S.charge_le d nn
  have small : (∑ x, d x) ≤ B+B := by
    unfold d
    rw [sum_add_distrib]
    exact add_le_add (S.hit_sum i) (S.hit_avg i)
  rw [S.expose]
  simp only [mean]
  refine bound.trans ((mul_le_mul_of_nonneg_left small (by have := S.pos; positivity)).trans ?_)
  exact le_of_eq (by ring)

end Data
end VTHam.Layers.Triples
end
end

section
/-!
# A6. The slack in Hall's inequality from simultaneous signed and absolute cuts

An increasing binary assignment on the retained edges has negative signed
gradient equal to its sampled energy. Returning to the original weights
uses each of the two tests once.
-/

noncomputable section
open Finset
open scoped Classical
open VT73 VT73.Orientation
open VT73.Nine VT73.Nine.Interface

namespace VTHam.Layers.Sampling.Frame

variable {I V : Type} [Fintype I] [Fintype V] (D : Frame V I)
  {F : V → ℝ} {w v : I → ℝ} {k δ : ℝ}

def signed (w : I → ℝ) (F : V → ℝ) := ∑ i, w i * D.edges.grad F i

lemma signed_deviation (w v : I → ℝ) (F : V → ℝ) :
    D.deviation w v id F = D.signed v F - D.signed w F := by
  simp only [deviation,signed,id_eq,sub_mul,sum_sub_distrib]

lemma decreasing (bin : Binary F) (v : I → ℝ)
    (inc : ∀ i, v i ≠ 0 → F (D.edges.tail i) ≤ F (D.edges.head i)) :
    D.signed v F = -D.edges.energy v F := by
  rw [signed,Orientation.energy,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases z : v i = 0
  · simp [z]
  have le : D.edges.grad F i ≤ 0 := sub_nonpos.mpr (inc i z)
  rw [← D.abs_grad bin,abs_of_nonpos le,mul_neg,neg_neg]

lemma signed_gap (ok : D.Controls w v δ) (bin : Binary F)
    (inc : ∀ i, v i ≠ 0 → F (D.edges.tail i) ≤ F (D.edges.head i)) :
    D.signed w F ≤ -D.edges.energy w F + 2*δ*D.grade w F := by
  have s := (abs_le.mp (ok F bin id (Or.inl rfl))).1
  have e := (abs_le.mp (ok F bin abs (Or.inr rfl))).1
  rw [D.signed_deviation, D.decreasing bin v inc] at s
  rw [D.absolute bin] at e
  linarith only [s,e]

/-- The numerical conditions are dimension-free. They are checked once
for the receiver's extension, and work for every later thinning. -/
theorem gap (ok : D.Controls w v δ) (bin : Binary F) (wn : ∀ i, 0 ≤ w i)
    (inc : ∀ i, v i ≠ 0 → F (D.edges.tail i) ≤ F (D.edges.head i))
    (dn : 0 ≤ δ) {C s : ℝ} (small : δ*C ≤ 1/8)
    (price : D.grade w F ≤ C*D.edges.energy w F)
    (defect : s ≤ D.signed w F + D.edges.energy w F / 4) :
    s ≤ -D.edges.energy w F / 2 := by
  have en : 0 ≤ D.edges.energy w F :=
    sum_nonneg (fun i _ => mul_nonneg (wn i) (sq_nonneg _))
  linarith only [D.signed_gap ok bin inc,defect,mul_le_mul_of_nonneg_left price dn,
    mul_le_mul_of_nonneg_right small en]

lemma zero_of_zero (ok : D.Controls w v δ) (bin : Binary F) (wn : ∀ i, 0 ≤ w i)
    (dn : 0 ≤ δ) {C : ℝ} (small : δ*C ≤ 1/8)
    (price : D.grade w F ≤ C*D.edges.energy w F) (zero : D.edges.energy v F = 0) :
    D.edges.energy w F = 0 := by
  have en : 0 ≤ D.edges.energy w F :=
    sum_nonneg (fun i _ => mul_nonneg (wn i) (sq_nonneg _))
  have e := (abs_le.mp (ok F bin abs (Or.inr rfl))).1
  rw [D.absolute bin,zero] at e
  linarith only [e,en,mul_le_mul_of_nonneg_left price dn,mul_le_mul_of_nonneg_right small en]

end VTHam.Layers.Sampling.Frame
end
end

section
/-!
# A3. From an arbitrary finite list of nonnegative weights to a simple sample

There is no lower bound on the initial positive weights. Each round is
applied only to the active indices. All endpoint expenses are measured on
the fixed original set, so the error under composition is multiplicative.
-/

noncomputable section
open Finset Real Filter
open scoped Classical
open VT73 VT73.Nine
open VT73.Orientation

namespace VTHam.Layers.Sampling

variable {I V : Type} [Fintype I] [Fintype V] {k : ℝ}

def Floor (k : ℝ) (w : I → ℝ) : Prop := ∀ i, w i = 0 ∨ 1/k ≤ w i

def Retains (k : ℝ) (w v : I → ℝ) : Prop :=
  Floor k v ∧ (∀ i, w i = 0 → v i = 0) ∧ ∀ i, v i ≤ max (w i) (1/k)

lemma Floor.nn {w : I → ℝ} (h : Floor k w) (kp : 0 < k) (i) : 0 ≤ w i := by
  rcases h i with z|le
  · exact z.ge
  · exact (by positivity : (0:ℝ) ≤ 1/k).trans le

lemma Retains.compose {w v u : I → ℝ} (one : 1 ≤ k)
    (a : Retains (k^32) w v) (b : Retains k v u) : Retains k w u := by
  have kp : 0 < k := zero_lt_one.trans_le one
  have cmp : 1/k^32 ≤ 1/k :=
    one_div_le_one_div_of_le kp (le_self_pow₀ one (by decide))
  refine ⟨b.1,fun i h => b.2.1 i (a.2.1 i h),?_⟩
  intro i
  refine (b.2.2 i).trans (max_le ?_ (le_max_right _ _))
  exact (a.2.2 i).trans (max_le_max le_rfl cmp)

lemma Retains.binary {w v : I → ℝ} (h : Retains k w v) (cap : ∀ i, w i ≤ 1/k) :
    ∃ x : I → Bool, v = normalized k x := by
  refine ⟨fun i => decide (v i ≠ 0), ?_⟩
  funext i
  rcases h.1 i with z|b
  · simp [normalized, Interface.kept, Sample.Draw.pick, z]
  · by_cases z : v i = 0
    · simp [normalized, Interface.kept, Sample.Draw.pick, z]
    have eq := le_antisymm ((h.2.2 i).trans (max_le (cap i) le_rfl)) b
    simp only [normalized, Interface.kept, Sample.Draw.pick, decide_eq_true z, if_true]
    exact eq

lemma eventually_floor {w : I → ℝ} (kp : 1 < k) (wn : ∀ i, 0 ≤ w i) :
    ∃ n : ℕ, Floor (k^(32^n : ℕ)) w := by
  have big : Tendsto (fun n : ℕ => k ^ (32^n : ℕ)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt kp).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (32:ℕ) by decide))
  have bound (i : I) : ∀ᶠ n : ℕ in atTop, w i = 0 ∨ 1/k^(32^n : ℕ) ≤ w i := by
    rcases (wn i).eq_or_lt with z|p
    · exact Eventually.of_forall (fun _ => Or.inl z.symm)
    filter_upwards [big.eventually (eventually_ge_atTop (1/w i))] with n high
    right
    have pos : 0 < k := by linarith
    rw [div_le_iff₀ (by positivity)]
    have a := (div_le_iff₀ p).mp high
    exact a.trans_eq (mul_comm _ _)
  exact (eventually_all.mpr bound).exists

namespace Frame
variable (D : Frame V I)

def restrict (S : Finset I) : Frame V S where
  edges := ⟨fun i => D.edges.tail i, fun i => D.edges.head i⟩
  P := D.P
  R := D.R
  τ := D.τ
  pos := D.pos
  smooth i := D.smooth i

lemma ends_restrict (S : Finset I) : (D.restrict S).ends ⊆ D.ends := by
  intro x hx
  rcases mem_union.mp hx with e|e
  · obtain ⟨i,_,eq⟩ := mem_image.mp e
    exact mem_union_left _ (mem_image.mpr ⟨i.val,mem_univ _,eq⟩)
  · obtain ⟨i,_,eq⟩ := mem_image.mp e
    exact mem_union_right _ (mem_image.mpr ⟨i.val,mem_univ _,eq⟩)

lemma grade_restrict (S : Finset I) (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (F : V → ℝ) :
    (D.restrict S).grade (fun i => w i) F ≤ D.grade w F := by
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  · let term (i) := w i * (D.edges.grad F i)^2
    change ∑ i : S, term i ≤ ∑ i, term i
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) term]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (nn _) (sq_nonneg _))
  · exact sum_le_sum_of_subset_of_nonneg (D.ends_restrict S) (fun _ _ _ => sq_nonneg _)

lemma controls_restrict (S : Finset I) (w v : I → ℝ) {α : ℝ} (an : 0 ≤ α)
    (nn : ∀ i, 0 ≤ w i) (same : ∀ i, i ∉ S → v i = w i)
    (good : (D.restrict S).Controls (fun i => w i) (fun i => v i) α) :
    D.Controls w v α := by
  intro F bin ψ valid
  have h := good F bin ψ valid
  have eq : (D.restrict S).deviation (fun i => w i) (fun i => v i) ψ F =
      D.deviation w v ψ F := by
    let term (i) := (v i - w i) * ψ (D.edges.grad F i)
    change ∑ i : S, term i = ∑ i, term i
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) term]
    exact sum_subset (subset_univ _) (fun i _ out => by simp [term, same i out])
  rw [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (D.grade_restrict S w nn F) an)

theorem thin (r : Ready k) (w : I → ℝ) (floor : Floor (k^32) w) :
    ∃ v : I → ℝ, Retains k w v ∧ D.Controls w v (quarter k / 4) := by
  let S := univ.filter (fun i => w i ≠ 0 ∧ w i < 1/k)
  have kp := r.pos
  have lo (i : S) : 1/k^32 ≤ w i :=
    (floor i).resolve_left (mem_filter.mp i.property).2.1
  have hi (i : S) : k * w i ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ kp).mp (mem_filter.mp i.property).2.2.le
  obtain ⟨x,ok⟩ := (D.restrict S).sample r (fun i => w i) lo hi
  let v (i : I) := if h : i ∈ S then normalized k x ⟨i,h⟩ else w i
  have same (i) (out : i ∉ S) : v i = w i := by simp [v,out]
  have alt (i) (mem : i ∈ S) : v i = 0 ∨ v i = 1/k := by
    rw [show v i = normalized k x ⟨i,mem⟩ from dif_pos mem]
    exact normalized_cases _ _ _
  refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases mem : i ∈ S
    · exact (alt i mem).imp_right Eq.ge
    rw [same i mem]
    by_cases z : w i = 0
    · exact Or.inl z
    exact Or.inr (le_of_not_gt (fun lt => mem (mem_filter.mpr ⟨mem_univ _,z,lt⟩)))
  · intro i z
    exact (same i (by simp [S,z])).trans z
  · intro i
    by_cases mem : i ∈ S
    · refine le_trans ?_ (le_max_right _ _)
      rcases alt i mem with h|h <;> rw [h]
      · positivity
    rw [same i mem]
    exact le_max_left _ _
  · have eq : (fun i : S => v i) = normalized k x := by
      funext i
      exact dif_pos i.property
    refine D.controls_restrict S w v (div_nonneg (quarter_pos kp).le (by norm_num))
      (floor.nn (pow_pos kp _)) same ?_
    rw [eq]
    exact ok

/-- The induction parameter counts the number of possible thinnings.
The error is bounded independently of that number. -/
theorem iterate (n : ℕ) (ready : ∀ t : ℝ, k ≤ t → Ready t) (w : I → ℝ)
    (floor : Floor (k^(32^n : ℕ)) w) :
    ∃ v : I → ℝ, Retains k w v ∧ D.Controls w v (quarter k) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero,pow_one] at floor
    have kp := (ready _ le_rfl).pos
    refine ⟨w, ⟨floor, fun _ h => h, fun _ => le_max_left _ _⟩, ?_⟩
    intro F _ ψ _
    have eq : D.deviation w w ψ F = 0 := by simp [deviation]
    rw [eq,abs_zero]
    exact mul_nonneg (quarter_pos kp).le (D.grade_nonneg (floor.nn kp) _)
  | succ n ih =>
    have r := ready _ le_rfl
    have up : k ≤ k^32 := le_self_pow₀ r.one (by decide)
    rw [pow_succ' (32:ℕ), pow_mul] at floor
    obtain ⟨v,a,b⟩ := ih (k := k^32) (fun t h => ready _ (up.trans h)) floor
    obtain ⟨u,c,e⟩ := D.thin r v a.1
    refine ⟨u,Retains.compose r.one a c, D.compose w v u
      (floor.nn (by have := r.pos; positivity))
      (div_nonneg (quarter_pos r.pos).le (by norm_num)) ?_ b e⟩
    have bound := quarter_next r.big
    have mid : quarter (k^32) ≤ 1 := quarter_small (r.one.trans up)
    linarith only [bound, mul_le_mul_of_nonneg_left mid (quarter_pos r.pos).le,
      quarter_pos r.pos]

theorem dilute (ready : ∀ t : ℝ, k ≤ t → Ready t) (w : I → ℝ)
    (nn : ∀ i, 0 ≤ w i) :
    ∃ v : I → ℝ, Retains k w v ∧ D.Controls w v (quarter k) := by
  obtain ⟨n,low⟩ := eventually_floor
    (show 1 < k by linarith only [(ready k le_rfl).big]) nn
  exact D.iterate n ready w low

theorem sample_all (ready : ∀ t : ℝ, k ≤ t → Ready t) (w : I → ℝ)
    (nn : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ 1/k) :
    ∃ x : I → Bool, (∀ i, w i = 0 → Interface.kept x i = 0) ∧
      D.Controls w (normalized k x) (quarter k) := by
  obtain ⟨v,hold,ok⟩ := D.dilute ready w nn
  obtain ⟨x,rfl⟩ := hold.binary cap
  refine ⟨x,?_,ok⟩
  intro i hi
  have h := hold.2.1 i hi
  exact (div_eq_zero_iff.mp h).resolve_right (ready k le_rfl).pos.ne'

end Frame
end VTHam.Layers.Sampling
end
end

section
/-!
# A4. A single guarantee for all pairs of endpoint colours

Weights on tuples are rescaled by k³ and the number of colours is k².
Only endpoint incidence is needed from the earlier colour calculus.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation VT73.Sample
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Eight.Pattern VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples.Data
open Sampling

variable {V I : Type} [Fintype V] {Q : I → Type}
  {m : ℕ} {B k : ℝ} {R P : Weight V}
  {S : Data Q m R P B}

structure Sized (S : Data Q m R P B) (k : ℝ) : Prop where
  ready : ReadyFor (16*B*B) k
  colors : (m:ℝ) = k^2
  bound : 4*(B*B) ≤ k^2
  low : ∀ a, 0 < S.weight a → 1/k^32 ≤ k^3 * S.weight a
  small : ∀ a, k^3 * S.weight a ≤ 1
  gradient : ∀ a, 0 < S.weight a → ∀ f,
    (R.avg f a.2.1 - R.avg f a.2.2)^2 ≤ (1/k^2)*P.energy f

namespace Sized

variable (r : S.Sized k) (g : Nine.Colors.Groups m)

def pairs : Pairs (S.Index g) V where
  W := P
  a a := a.val.2.1
  b a := a.val.2.2
  μ a := k^3 * S.wt g a
  τ := 1/k^2
  pos := by have := r.ready.toReady.pos; positivity
  nn a := le_trans (by positivity) (r.low _ (info a).2.1)
  small a := r.small _

lemma load [Fintype I] (i : I) :
    2 * (∑ a ∈ (S.scene g).incident i, (r.pairs g).μ a) ≤ 16*B*B/k := by
  have kp : 0 < k := by linarith only [r.ready.big]
  have estimate : (∑ a ∈ (S.scene g).incident i, S.wt g a) ≤
      (2*B*B) * (2/(m:ℝ))^2 := by
    refine le_trans ?_ (S.middle_mass g i)
    rw [Middle.incident,sum_filter]
    refine sum_le_sum fun a _ => ?_
    have nn : 0 ≤ S.wt g a := S.weight_nn a.val
    split
    · rename_i h
      exact le_mul_of_one_le_right nn (S.use_one g i a h)
    · exact mul_nonneg nn (S.uses_nn _ _)
  change 2 * (∑ a ∈ (S.scene g).incident i, k^3 * S.wt g a) ≤ _
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left estimate
    (by positivity : 0 ≤ k^3)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [r.colors]
  field_simp
  ring

variable [Fintype I] [∀ i, Fintype (Q i)]
  (p : (i : I) → Q i → ℝ)

def Z := (S.scene g).test (r.pairs g) p (fun x => max x 0) positivePart_dominated

lemma count (i : I) : (((r.Z g p).positions i).card:ℝ) ≤ k^37 := by
  have kp : 0 < k := by linarith only [r.ready.big]
  let J := (r.Z g p).positions i
  have nonneg (a : Quad V) : 0 ≤ S.weight a * S.allUses i a :=
    mul_nonneg (S.weight_nn _) (S.all_nn _ _)
  have estimate : (∑ a : S.Index g, S.weight a.val * S.allUses i a.val) ≤ 4*(B*B) := by
    rw [← sum_subtype (S.group g) (fun _ => Iff.rfl)
      (fun a => S.weight a * S.allUses i a)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => nonneg a).trans
      (S.all_mass i)
  have bound : (J.card:ℝ) * (1/k^32) ≤ k^5 := by
    calc
      _ = ∑ _ ∈ J, (1/k^32:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ a : S.Index g, k^3 * (S.weight a.val * S.allUses i a.val) := by
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ J)
          fun a _ _ => mul_nonneg (by positivity : 0 ≤ k^3) (nonneg a.val))
        refine sum_le_sum fun a ha => ?_
        have hit : i ∈ (S.scene g).used a ∪ (S.scene g).need a := (mem_filter.mp ha).2
        have hpos := (info a).2.1
        rw [← mul_assoc]
        exact (r.low a.val hpos).trans (le_mul_of_one_le_right
          (mul_nonneg (by positivity) hpos.le) (S.touched g i a hit))
      _ ≤ k^3*k^2 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (estimate.trans r.bound) (by positivity)
      _ = _ := by ring
  rw [mul_one_div, div_le_iff₀ (by positivity)] at bound
  exact bound.trans_eq (by ring)

lemma bill (i : I) : ∑ g, (r.Z g p).price k 640 i ≤ 1/k^599 := by
  have kp := r.ready.toReady.pos
  have eq : k^(-(640:ℝ)) = 1/k^640 := by
    rw [Real.rpow_neg kp.le,one_div]
    norm_cast
  refine le_trans (sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (r.count h p i)
    (by positivity : 0 ≤ k^(-(640:ℝ)))) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,r.colors,eq]
  field_simp <;> exact le_rfl

include r in
lemma few (a : S.Index g) :
    (((S.scene g).used a ∪ (S.scene g).need a).card:ℝ) ≤ k^32 := by
  have u : ((S.scene g).need a).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have h := (card_union_le ((S.scene g).used a) ((S.scene g).need a)).trans
    (Nat.add_le_add ((S.scene g).size a) u)
  exact (show ((((S.scene g).used a ∪ (S.scene g).need a).card):ℝ) ≤ 4
    by exact_mod_cast h).trans (r.ready.big.trans (le_self_pow₀ r.ready.toReady.one (by decide)))

def passed (x : ∀ i, Q i) :=
  ∀ F, Binary F → |(r.Z g p).score ((r.pairs g).grad F) x| ≤
    quarter k * allowance (r.pairs g) R F

theorem family (hp : ∀ t, p t ∈ laws (Q t)) :
    Guaranteed p (fun _ => slack k) (fun _ => 1/k^599)
      (fun x => ∀ g, r.passed g p x) := by
  refine (Guaranteed.family univ (fun g => (r.Z g p).price k 640)
    (fun g => r.passed g p) ?_).weaken (r.bill p) (fun x ok g => ok g (mem_univ _))
  intro h
  exact (S.scene h).guarantee (P := r.pairs h) p hp _ positivePart_dominated r.ready
    (fun a => r.gradient _ (info a).2.1) (fun a => r.low _ (info a).2.1)
    (r.few h) (r.load h)

lemma residual_bound (F : V → ℝ) :
    (∑ h, VTHam.Layers.residual (r.pairs h) R F) ≤ 8*k^2*P.energy F := by
  have ends : Nine.Colors.Colored r.pairs S.hue := by
    intro h a
    have e := (info a).1
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  let d (x : V) := (F x - R.avg F x)^2
  have inner (h : Nine.Colors.Groups m) :
      VTHam.Layers.residual (r.pairs h) R F =
        ∑ x, if x ∈ Nine.Cost.ends (r.pairs h) then d x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  simp_rw [inner]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, (2*(m:ℝ))*d x := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nine.Colors.incidence r.pairs ends x) (sq_nonneg _)
    _ ≤ 2*(m:ℝ)*(2*(2*P.energy F)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((R.avg_error_sq F).trans
        (mul_le_mul_of_nonneg_left (S.compare F) (by norm_num))) (by positivity)
    _ = _ := by rw [r.colors]; ring

lemma mass_bound {F} (bin : Binary F) :
    (∑ h, (r.pairs h).weight ((r.pairs h).grad F)) ≤ k^3 * (9*B*P.energy F) := by
  let f (a : Quad V) := gap F a.2.1 a.2.2
  have h (g : Nine.Colors.Groups m) :
      (r.pairs g).weight ((r.pairs g).grad F) =
        k^3 * ∑ a : S.Index g, S.wt g a * f a.val := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    change k^3 * S.wt g a * (F a.val.2.1 - F a.val.2.2)^2 = _
    rw [binary_sq bin,mul_assoc]
  have all : (∑ g, (r.pairs g).weight ((r.pairs g).grad F)) =
      k^3 * ∑ a ∈ univ.filter S.clean, S.weight a * f a := by
    rw [sum_congr rfl (fun g _ => h g),← mul_sum,S.regroup,sum_filter]
  rw [all]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r.ready.toReady.pos.le 3)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset S.clean univ)
    (fun a _ _ => mul_nonneg (S.weight_nn a) (gap_nn _ _ _))).trans (S.expanded_cost bin)

lemma budget {F} (bin : Binary F) :
    (∑ h, allowance (r.pairs h) R F) ≤ k^3 * ((9*B+288)*P.energy F) := by
  have kp : 0 < k := by linarith only [r.ready.big]
  have factor : (∑ h : Nine.Colors.Groups m, (r.pairs h).τ * (r.pairs h).W.energy F) =
      k^2 * P.energy F := by
    change (∑ _ : Nine.Colors.Groups m, (1/k^2) * P.energy F) = _
    rw [sum_const,nsmul_eq_mul,card_univ]
    simp only [Nine.Colors.Groups,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,r.colors]
    field_simp
  have le : k^2 * P.energy F ≤ k^3 * P.energy F :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [r.ready.big] : 1 ≤ k)
      (by norm_num)) (P.energy_nonneg F)
  unfold allowance
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, factor]
  linarith only [r.mass_bound bin,r.residual_bound F,le]

end Sized

variable [Fintype I] [∀ i, Fintype (Q i)]
  (S : Data Q m R P B) (p : (i : I) → Q i → ℝ)

/-- The score prior to restoring the two endpoint colours excluded
by the opposite middle point. -/
def term (x : ∀ i, Q i) (F : V → ℝ) (a : Quad V) :=
  if S.take a.2.1 a.2.2 x then
    (max (F a.2.1 - F a.2.2) 0) * (S.obs a.1.1 a.1.2 x - E p (S.obs a.1.1 a.1.2))
  else 0

def total (x : ∀ i, Q i) (F : V → ℝ) :=
  ∑ a, if S.clean a then S.weight a * S.term p x F a else 0

variable {S} (r : S.Sized k)

lemma Sized.total_eq (x : ∀ i, Q i) (F : V → ℝ) :
    (∑ h, (r.Z h p).score ((r.pairs h).grad F) x) = k^3 * S.total p x F := by
  rw [total,← S.regroup,Finset.mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ((S.scene h).part (r.pairs h) p (fun t => max t 0)
    x a ((r.pairs h).grad F a)) = _
  unfold Middle.part
  change (if S.take a.val.2.1 a.val.2.2 x then
    k^3 * S.wt h a * max (F a.val.2.1 - F a.val.2.2) 0 *
      (S.obs a.val.1.1 a.val.1.2 x - E p (S.obs a.val.1.1 a.val.1.2)) else 0) = _
  by_cases hit : S.take a.val.2.1 a.val.2.2 x <;> simp [term,hit,mul_assoc]

include r in
theorem Sized.guarantee (hp : ∀ t, p t ∈ laws (Q t)) :
    Guaranteed p (fun _ => slack k) (fun _ => 1/k^599)
      (fun x => ∀ F, Binary F →
        |S.total p x F| ≤ quarter k * ((9*B+288)*P.energy F)) := by
  have kp : 0 < k := by linarith only [r.ready.big]
  refine (r.family p hp).weaken (fun _ => le_rfl) ?_
  intro x good F bin
  apply le_of_mul_le_mul_left _ (show 0 < k^3 by positivity)
  rw [← abs_of_pos (show 0 < k^3 by positivity), ← abs_mul, ← r.total_eq p x F]
  calc
    _ ≤ ∑ h, |(r.Z h p).score ((r.pairs h).grad F) x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, quarter k * allowance (r.pairs h) R F :=
      sum_le_sum fun h _ => good h F bin
    _ ≤ quarter k * (k^3 * ((9*B+288)*P.energy F)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (r.budget bin) (quarter_pos kp).le
    _ = _ := by rw [abs_of_pos (show 0 < k^3 by positivity)]; ring

end VTHam.Layers.Triples.Data
end
end

section
/-!
# A3 and A6. From a cut sample to a graph on the original vertices

The cut cost counts both directions of each edge. We measure the
endpoint residual with respect to the original uniform walk.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Nine
open VT73.Orientation VT73.Nine.Interface
open VT73.Ten.Layers

namespace VTHam.Layers

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  {R P : Weight V} {d μ τ k : ℝ} {σ : V → ℝ} {S : Finset V}

lemma Smoothing.positive (H : Smoothing G R P d μ) : Metric.Positive G P := by
  intro u v h
  exact (half_pos (H.uniform.positive u v h)).trans_le (H.lower _ _)

lemma Smoothing.pairing (H : Smoothing G R P d μ) (s : Sides R σ) : Sides P σ := by
  refine ⟨s.sign,?_⟩
  intro x y h
  apply s.opposite
  apply H.uniform.positive
  exact of_not_not fun no => h.ne' (H.support _ _ no)

namespace Sampling

lemma scaled_energy (D : Orientation V I) (x : I → Bool) (F : V → ℝ) (kp : 0 < k) :
    D.energy (kept x) F = k * D.energy (normalized k x) F := by
  rw [Orientation.energy,Orientation.energy, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold normalized
  field_simp

lemma Frame.cost {D : Frame V I} {w v : I → ℝ} {δ : ℝ}
    (ok : D.Controls w v δ) {F : V → ℝ} (bin : Binary F) :
    |D.edges.energy v F - D.edges.energy w F| ≤ δ*D.grade w F := by
  rw [← D.absolute bin]
  exact ok F bin _ (Or.inr rfl)

lemma Frame.pointGrade (D : Frame V I) (H : Smoothing G D.R D.P d μ)
    (ts : D.τ ≤ 1) (w : I → ℝ) (x : V) :
    D.grade w (sel {x}) ≤ D.edges.energy w (sel {x}) + 160 := by
  have diag := H.support x x (G.loopless.irrefl x)
  have one : D.P.energy (sel {x}) = 1 := by
    rw [energy_pairing]
    simp [sel,Weight.avg,diag,mul_ite,ite_mul]
  have total : (∑ y ∈ D.ends, (sel {x} y - D.R.avg (sel {x}) y)^2) ≤
      2*D.R.energy (sel {x}) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (D.R.avg_error_sq _)
  unfold grade defect
  rw [one]
  linarith only [total,H.dominates (sel {x}),one,ts]

structure Choice (H : Smoothing G R P d μ) (τ : ℝ) : Prop where
  smooth : 54/(μ*d) ≤ τ
  small : τ ≤ 1

namespace Choice

variable {H : Smoothing G R P d μ}

lemma pos (a : Choice H τ) : 0 < τ := by
  have dp := H.uniform.pos
  have mp := H.pos
  exact (by positivity : 0 < 54/(μ*d)).trans_le a.smooth

def frame (a : Choice H τ) (S : Finset V) (σ : V → ℝ) : Frame V ↥(arcs P S σ) where
  edges := (ori P S σ).project Subtype.val
  P := P
  R := R
  τ := τ
  pos := a.pos
  smooth i F := by
    have adj : G.Adj i.val.1 i.val.2 := of_not_not fun no =>
      (arc_pos i).ne' (H.support _ _ no)
    exact (H.gradient _ _ adj F).trans (mul_le_mul_of_nonneg_right a.smooth (P.energy_nonneg F))

lemma endpoints (a : Choice H τ) : (a.frame S σ).ends ⊆ S := by
  have inside : ∀ i : ↥(arcs P S σ), i.val.1 ∈ S ∧ i.val.2 ∈ S :=
    fun i => mem_product.mp (mem_filter.mp i.property).1
  apply union_subset
  · exact image_subset_iff.mpr (fun i _ => (inside i).1)
  exact image_subset_iff.mpr (fun i _ => (inside i).2)

lemma allowance (a : Choice H τ) (w : ↥(arcs P S σ) → ℝ) (F : V → ℝ) :
    (a.frame S σ).grade w F ≤ (ori P S σ).energy w (Ten.Layers.restrict S F) +
      32 * (τ * P.energy F + ∑ x ∈ S, (F x - R.avg F x)^2) := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg a.endpoints
    (fun _ _ _ => sq_nonneg _))) (by norm_num))

lemma graph_le (H : Smoothing G R P d μ) (s : Sides P σ)
    (x : ↥(arcs P S σ) → Bool) : graph x s ≤ G := by
  intro u v edge
  by_contra h
  have absent {b c : V} (off : ¬ G.Adj b c) : (b,c) ∉ arcs P S σ := by
    intro hbc
    have hp : 0 < P.w b c := (arc_data (⟨(b,c),hbc⟩ : ↥(arcs P S σ))).2.2
    exact hp.ne' (H.support _ _ off)
  have fwd := absent h
  have rev := absent (show ¬ G.Adj v u from fun a => h a.symm)
  change entry x u v = 1 at edge
  simp [entry,oriented,fwd,rev] at edge

lemma cost_eq (a : Choice H τ) (s : Sides P σ)
    (x : ↥(arcs P S σ) → Bool) (kp : 0 < k) {F : V → ℝ} (bin : Binary F) :
    edgeCost (graph x s) F =
      2 * (k * (a.frame S σ).edges.energy (normalized k x) F) := by
  have br : Binary (Ten.Layers.restrict S F) := fun i => bin i.val
  rw [edgeCost_eq x s,tv_binary _ _ br,← scaled_energy _ _ _ kp]
  rfl

lemma raw_eq (a : Choice H τ) (s : Sides P σ) {F : V → ℝ} (bin : Binary F) :
    (a.frame univ σ).edges.energy (raw P univ σ) F = P.energy F := by
  have e := arc_energy s univ bin
  rw [inside,all_gap P bin] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e

lemma full_grade (a : Choice H τ) (s : Sides P σ) {F : V → ℝ} (bin : Binary F) :
    (a.frame univ σ).grade (raw P univ σ) F ≤ 161*P.energy F := by
  refine (a.allowance _ F).trans ?_
  have eq : (ori P univ σ).energy (raw P univ σ) (Ten.Layers.restrict univ F) = P.energy F :=
    a.raw_eq s bin
  linarith only [eq, R.avg_error_sq F,H.dominates F,
    mul_le_mul_of_nonneg_right a.small (P.energy_nonneg F)]

end Choice
end Sampling
end VTHam.Layers
end

/-!
# A3. Initial bounded-degree connected comparison graph

A singleton cut controls the degree. The other cuts force connectivity.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Nine
open VT73.Orientation VT73.Nine.Interface
open VT73.Ten.Layers

namespace VTHam.Layers

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {R P : Weight V} {d μ k : ℝ} {σ : V → ℝ}

lemma energy_point (s : Metric.OnGraph G P) (x : V) : P.energy (sel {x}) = 1 := by
  have h := point_sum P.w P.symm (fun u => s u u (G.loopless.irrefl u)) x
  rw [all_gap P (sel_binary _),P.stochastic] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h

lemma linked (s : Metric.OnGraph G P) (pos : Metric.Positive G P)
    (conn : G.Connected) (kp : 0 < k)
    (cut : ∀ F, Binary F → k*P.energy F ≤ edgeCost H F) :
    H.Connected := by
  refine { preconnected := ?_, nonempty := conn.nonempty }
  intro x y
  let U := univ.filter (H.Reachable x)
  have z : P.energy (sel U) = 0 := by
    have h := cut (sel U) (sel_binary U)
    rw [show edgeCost H (sel U) = 0 from edge_zero H x] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h kp) (P.energy_nonneg _)
  have eq := (Metric.arcs G).constant_of_energy_zero pos.half_pos
    (Metric.arcs_connected conn) ((s.energy _).trans z) x y
  have hx : x ∈ U := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl x⟩
  by_contra hy
  have h : y ∉ U := fun h => hy (mem_filter.mp h).2
  simp [sel,hx,h] at eq

namespace Sampling

theorem backbone (A : Smoothing G R P d μ) (conn : G.Connected) (s : Sides P σ)
    (ready : ∀ t : ℝ, k ≤ t → Ready t)
    (tiny : 322 * quarter k ≤ 1) (smooth : 54/(μ*d) ≤ 1)
    (cap : 1/d + μ ≤ 1/k) :
    ∃ H, Backbone G H P k := by
  let a : Choice A 1 := ⟨smooth,le_rfl⟩
  have kp := (ready k le_rfl).pos
  have qn := (quarter_pos kp).le
  have bound (i : ↥(arcs P univ σ)) : raw P univ σ i ≤ 1/k :=
    (A.cap i.val.1 i.val.2).trans cap
  obtain ⟨x,_,ok⟩ := (a.frame univ σ).sample_all ready (raw P univ σ)
    (fun i => (arc_pos i).le) bound
  have cuts (F : V → ℝ) (bin : Binary F) :
      k*P.energy F ≤ edgeCost (graph x s) F ∧ edgeCost (graph x s) F ≤ 4*k*P.energy F := by
    have nn := P.energy_nonneg F
    have close := (Frame.cost ok bin).trans
      (mul_le_mul_of_nonneg_left (a.full_grade s bin) qn)
    rw [a.raw_eq s bin] at close
    have h := mul_le_mul_of_nonneg_right tiny nn
    have error : |(a.frame univ σ).edges.energy (normalized k x) F - P.energy F| ≤
        P.energy F / 2 := close.trans (by linarith only [h])
    have lo := mul_le_mul_of_nonneg_left (abs_le.mp error).1 kp.le
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp error).2 kp.le
    rw [a.cost_eq s x kp bin]
    constructor <;> linarith only [lo,hi,mul_nonneg kp.le nn]
  refine ⟨graph x s,Choice.graph_le A s x,
    linked A.support A.positive conn kp (fun F bin => (cuts F bin).1),?_,cuts⟩
  intro v
  have degree := cuts (sel {v}) (sel_binary _)
  rw [energy_point A.support,point_cost] at degree
  constructor <;> linarith only [degree.1, degree.2]

/-- The conditions on k are absolute. -/
theorem eventually_tiny : ∀ᶠ k : ℝ in Filter.atTop, 322 * quarter k ≤ 1 := by
  have grow : Filter.Tendsto (fun k : ℝ => √(√k)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  filter_upwards [grow.eventually (Filter.eventually_ge_atTop 322)] with k big
  have pos : 0 < √(√k) := by linarith only [big]
  unfold quarter
  rw [← mul_div_assoc,mul_one]
  exact (div_le_one pos).mpr big

end Sampling
end VTHam.Layers
end
end

section
/-!
# Products of independent edge samples

A per-input local-lemma guarantee transfers across an embedding. In
particular, using a physical edge in two layers gives two independent
trials. The two layers do not have to use the same edge index type.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Nine
open VT73.Simplified VT73.Selection VT73.Sample

namespace VTHam.Layers.Coins

variable {I J : Type} [Fintype I] [Fintype J] {p η c : ℝ}

def coins (I : Type) (p : ℝ) := Draw.coin (fun _ : I => p)

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma event (p : ℝ) (A : (I → Bool) → Prop) :
    prob (coins I p) A = E (coins I p) (fun x => ind (A x)) := by
  simp [prob, E, ind, mul_ite]

lemma cylinder (e : I ↪ J) (p : ℝ) (y : I → Bool) :
    prob (coins J p) (fun x => x ∘ e = y) = joint (coins I p) y := by
  let v (j : J) (b : Bool) : ℝ :=
    if h : ∃ i, e i = j then ind (b = y h.choose) else 1
  have entry (i b) : v (e i) b = ind (b = y i) := by
    have h : ∃ a, e a = e i := ⟨i,rfl⟩
    simp only [v,dif_pos h,e.injective h.choose_spec]
  have elsewhere (j : J) (out : j ∉ univ.map e) (b) : v j b = 1 := by
    have no : ¬ ∃ i, e i = j := by simpa using out
    simp only [v,dif_neg no]
  have prod (x : J → Bool) : ind (x ∘ e = y) = ∏ j, v j (x j) := by
    rw [← prod_subset (subset_univ (univ.map e)) (fun j _ h => elsewhere j h _), prod_map]
    by_cases h : x ∘ e = y
    · rw [show ind (x ∘ e = y) = 1 by simp [ind,h]]
      exact (prod_eq_one fun i _ => by rw [entry]; simp [ind, show x (e i) = y i from congrFun h i]).symm
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [show ind (x ∘ e = y) = 0 by simp [ind,h]]
      exact (prod_eq_zero (mem_univ i) (by rw [entry]; exact if_neg hi)).symm
  rw [event]
  refine (E_congr _ prod).trans ((Draw.product_E (fun _ : J => p) v).trans ?_)
  rw [← prod_subset (subset_univ (univ.map e)) (fun j _ h => by simp [elsewhere j h]),
    prod_map]
  refine prod_congr rfl fun i _ => ?_
  rw [entry,entry]
  cases f : y i <;> simp [coins,Draw.coin,ind,f]

/-- Taking the indicated coordinates of the larger sample gives exactly
the smaller law. This also covers an empty layer. -/
lemma marginal (e : I ↪ J) (p : ℝ) (A : (I → Bool) → Prop) :
    prob (coins J p) (fun x => A (x ∘ e)) = prob (coins I p) A := by
  have eq (x : J → Bool) : ind (A (x ∘ e)) =
      ∑ y, ind (A y) * ind (x ∘ e = y) := by
    simp [ind,mul_ite]
  rw [event]
  refine (E_congr _ eq).trans ?_
  rw [E_sum]
  unfold prob
  refine sum_congr rfl fun y _ => ?_
  rw [E_mul, ← event, cylinder]
  simp [ind,ite_mul]

def slice (e : I ↪ J) (c : ℝ) (j : J) := if ∃ i, e i = j then c else 0

/-- A guarantee on embedded inputs only charges the image of the embedding. -/
lemma transfer (e : I ↪ J) {A : (I → Bool) → Prop}
    (h : Guaranteed (coins I p) (fun _ => η) (fun _ => c) A) :
    Guaranteed (coins J p) (fun _ => η) (slice e c)
      (fun x => A (x ∘ e)) := by
  obtain ⟨B,ft,U,F,dep,ne,pay,get⟩ := h
  refine ⟨B,ft,fun b => (U b).map e,fun b x => F b (x ∘ e),?_,?_,?_,?_⟩
  · intro b x y agree
    exact dep b _ _ fun i hi => agree (e i) (mem_map.mpr ⟨i,hi,rfl⟩)
  · intro b
    exact (ne b).map
  · intro j
    dsimp only [slice]
    by_cases m : ∃ i, e i = j
    · rw [if_pos m]
      obtain ⟨i,rfl⟩ := m
      simpa only [mem_map',marginal, sum_map] using pay i
    · have no (b) : j ∉ (U b).map e := by
        intro hit
        obtain ⟨i,_,eq⟩ := mem_map.mp hit
        exact m ⟨i,eq⟩
      simp [no,m]
  · exact fun x => get (x ∘ e)

/-- Combine an arbitrary family with disjoint tagged inputs, at the same
price per trial as one layer. -/
theorem tagged {K : Type} [Fintype K] (X : K → Type) [∀ k, Fintype (X k)]
    (A : ∀ k, (X k → Bool) → Prop)
    (h : ∀ k, Guaranteed (coins (X k) p) (fun _ => η) (fun _ => c) (A k)) :
    Guaranteed (coins (Sigma X) p) (fun _ => η) (fun _ => c)
      (fun x => ∀ k, A k (fun i => x ⟨k,i⟩)) := by
  let e (k : K) : X k ↪ Sigma X := Function.Embedding.sigmaMk k
  let cost (k : K) := slice (e k) c
  refine (Guaranteed.family univ cost (fun k x => A k (x ∘ e k))
    (fun k => transfer (e k) (h k))).weaken ?_ ?_
  · rintro ⟨a,v⟩
    have eq (k) : (∃ i, e k i = (⟨a,v⟩ : Sigma X)) ↔ k = a := by
      constructor
      · rintro ⟨i,h⟩
        exact congrArg Sigma.fst h
      · rintro rfl
        exact ⟨v,rfl⟩
    simp [cost,slice,eq]
  · exact fun x ok k => ok k (mem_univ _)

end VTHam.Layers.Coins
end

/-!
# A3 and A7. Stop one round before the final edge sample

The set S of candidates is determined before any fixed edges or exclusion
relations are given. The independent bits for S still carry the full local
lemma guarantee, with spare capacity for the exclusion tests.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Nine
open VT73.Orientation

namespace VTHam.Layers.Sampling

variable {I V : Type} [Fintype I] [Fintype V] {k : ℝ}

def candidate (S : Finset I) (k : ℝ) (i : I) : ℝ :=
  if i ∈ S then 1 / k^32 else 0

def keep (S : Finset I) (x : S → Bool) (i : I) : Bool :=
  if h : i ∈ S then x ⟨i,h⟩ else false

def chance (k : ℝ) : ℝ := k * (1/k^32)

lemma chance_valid (r : Ready k) : 0 ≤ chance k ∧ chance k ≤ 1 := by
  have kp := r.pos
  unfold chance
  rw [← mul_div_assoc,mul_one]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_self_pow₀ r.one (by decide))⟩

namespace Frame

variable (D : Frame V I)

/-- Both candidate sparsity and the final guarantee refer to the original
weight vector, with an endpoint allowance only on its original index list. -/
structure Deferred (w : I → ℝ) (k : ℝ) (S : Finset I) : Prop where
  support : ∀ i ∈ S, 0 < w i
  first : D.Controls w (candidate S k) (quarter (k^32))
  last : Guaranteed (Coins.coins S (chance k)) (fun _ => slack k) (fun _ => pay k)
    (fun x => D.Controls w (normalized k (keep S x)) (quarter k))

theorem defer (ready : ∀ t : ℝ, k ≤ t → Ready t)
    (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (small : ∀ i, w i ≤ 1/k^32) :
    ∃ S : Finset I, D.Deferred w k S := by
  have r := ready _ le_rfl
  have up : k ≤ k^32 := le_self_pow₀ r.one (by decide)
  obtain ⟨a,holds,first⟩ := D.sample_all (k := k^32) (fun t h => ready _ (up.trans h))
    w nn small
  let S := Sample.Draw.selected a
  have eq : normalized (k^32) a = candidate S k := by
    funext i
    cases h : a i <;> simp [normalized,Interface.kept,Sample.Draw.pick,candidate,
      S,Sample.Draw.selected,h]
  rw [eq] at first
  refine ⟨S,?_,first,?_⟩
  · intro i hi
    refine (nn i).lt_of_ne ?_
    intro z
    have p := holds i z.symm
    simp [Interface.kept, Sample.Draw.pick,(mem_filter.mp hi).2] at p
  · have h := (D.restrict S).batch r (fun _ => 1/k^32)
      (fun _ => le_rfl) (fun _ => (chance_valid r).2)
    refine h.weaken (fun _ => le_rfl) ?_
    intro x ok
    have kp := r.pos
    refine D.compose (β := quarter k / 4) w (candidate S k) _ nn
      (div_nonneg (quarter_pos kp).le (by norm_num)) ?_ first ?_
    · have bound := quarter_next r.big
      have mid : quarter (k^32) ≤ 1 := quarter_small (r.one.trans up)
      linarith only [bound, mul_le_mul_of_nonneg_left mid (quarter_pos kp).le, quarter_pos kp]
    refine D.controls_restrict S _ _ (div_nonneg (quarter_pos kp).le (by norm_num))
      (fun i => by unfold candidate; split <;> positivity) ?_ ?_
    · intro i out
      simp [candidate,normalized,keep,out,Interface.kept,Sample.Draw.pick]
    · have c : (fun i : S => candidate S k i) = fun _ => 1/k^32 := by
        funext i
        exact if_pos i.property
      have n : (fun i : S => normalized k (keep S x) i) = normalized k x := by
        funext i
        simp [normalized,Interface.kept,keep,i.property]
      rw [c,n]
      exact ok

end Frame

/-- All final layer samples are chosen together. The extra condition can
be given after the candidate sets, with a common budget per labelled edge. -/
theorem finish {K : Type} [Fintype K] (X : K → Type) [∀ j, Fintype (X j)]
    (D : ∀ j, Frame V (X j)) (w : ∀ j, X j → ℝ) (S : ∀ j, Finset (X j))
    (r : Ready k) (h : ∀ j, (D j).Deferred (w j) k (S j))
    (extra : ((Σ j, ↥(S j)) → Bool) → Prop)
    (budget : Guaranteed (Coins.coins (Σ j, ↥(S j)) (chance k))
      (fun _ => slack k) (fun _ => slack k/2) extra) :
    ∃ x, extra x ∧ ∀ j, (D j).Controls (w j)
      (normalized k (keep (S j) (fun i => x ⟨j,i⟩))) (quarter k) := by
  have all := Coins.tagged (fun j => ↥(S j))
    (fun j x => (D j).Controls (w j) (normalized k (keep (S j) x)) (quarter k))
    (fun j => (h j).last)
  obtain ⟨x,_,ok⟩ := chooseGuaranteed (budget.combine all)
    (Sample.Draw.law (p := fun _ => chance k) (fun _ => chance_valid r))
    (fun _ => r.slack_bound.2) (fun _ => by linarith only [r.pay_bound])
  exact ⟨x,ok⟩

end VTHam.Layers.Sampling
end

/-!
# A7. The additional local lemma budget for short records

A record uses a set of distinct, layer-labelled candidate edges. The
numerical estimate only needs at least 321 of them, so it applies to
the longer records of the graph construction.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Nine
open VT73.Simplified VT73.Selection VT73.Sample

namespace VTHam.Layers.Sampling.Records

variable {I B : Type} [Fintype I] [Fintype B] {k C : ℝ}

def present (S : Finset I) (x : I → Bool) := ∀ i ∈ S, x i = true

lemma probability (S : Finset I) (p : ℝ) :
    prob (Coins.coins I p) (present S) = p^S.card := by
  let e : S ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : present S = (fun x : I → Bool => x ∘ e = fun _ => true) := by
    funext x
    apply propext
    constructor
    · exact fun h => funext fun i => h i i.property
    · exact fun h i hi => congrFun h ⟨i,hi⟩
  rw [eq,Coins.cylinder]
  simp [joint,Coins.coins,Draw.coin]

lemma paid (r : Ready k) (S : Finset I) :
    prob (Coins.coins I (chance k)) (present S) *
      exp (2 * ∑ _i ∈ S, slack k) ≤ (2 * chance k)^S.card := by
  have kp := r.pos
  have sp := r.slack_bound.1
  have bound : 2*slack k ≤ 1/2 := r.light.trans
    (one_div_le_one_div_of_le (by norm_num)
      ((by linarith only [r.big] : 2 ≤ k).trans (le_self_pow₀ r.one (by decide))))
  have est : exp (2*slack k) ≤ 2 := by
    have up := Real.exp_le_exp.mpr bound
    have aux := exp_quad (show |(1:ℝ)/2| ≤ 1 by norm_num)
    exact up.trans (aux.trans (by norm_num))
  rw [probability,sum_const,nsmul_eq_mul,
    show 2 * ((S.card:ℝ) * slack k) = (S.card:ℝ) * (2 * slack k) by ring,
    Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (chance_valid r).1 (exp_pos _).le)
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right est (chance_valid r).1) _

lemma geometric (N : ℕ) : ∑ m ∈ range N, ((1:ℝ)/2)^m ≤ 2 - 2*(1/2:ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih]

lemma level (r : Ready k) (cn : 0 ≤ C) (large : 2*C ≤ k)
    (m : ℕ) (long : 321 ≤ m) :
    (C*k^28)^m * (2*chance k)^m ≤ ((1:ℝ)/2)^m * (slack k/4) := by
  have kp := r.pos
  have edge : (C*k^28)*(2*chance k) ≤ (1/k)*(1/k) := by
    unfold chance
    field_simp
    <;> linarith only [large]
  have half : 1/k ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [r.big])
  have low : (1/k)^m ≤ slack k/4 := by
    rw [one_div_pow]
    refine (one_div_le_one_div_of_le (by positivity : 0 < k^321)
      (pow_le_pow_right₀ r.one long)).trans ?_
    unfold slack
    rw [show (321:ℕ) = 320+1 by decide, pow_succ]
    field_simp
    <;> linarith only [r.big]
  rw [← mul_pow]
  have cp := (chance_valid r).1
  refine (pow_le_pow_left₀ (by positivity) edge m).trans ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) half m) low (by positivity) (by positivity)

lemma total (r : Ready k) (cn : 0 ≤ C) (large : 2*C ≤ k)
    (U : B → Finset I) (long : ∀ b, 321 ≤ (U b).card)
    (i : I) (count : ∀ m : ℕ,
      (((univ.filter fun b => i ∈ U b).filter fun b => (U b).card = m).card : ℝ)
        ≤ (C*k^28)^m) :
    (∑ b, if i ∈ U b then prob (Coins.coins I (chance k)) (present (U b)) *
      exp (2 * ∑ _j ∈ U b, slack k) else 0) ≤ slack k/2 := by
  let S := univ.filter fun b => i ∈ U b
  let N := Fintype.card I + 1
  have maps : ∀ b ∈ S, (U b).card ∈ range N :=
    fun b _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have sn : 0 ≤ slack k := r.slack_bound.1.le
  have pn : 0 ≤ 2*chance k := mul_nonneg (by norm_num) (chance_valid r).1
  rw [← sum_filter,← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ m ∈ range N, ((1:ℝ)/2)^m * (slack k/4) := by
      refine sum_le_sum fun m _ => ?_
      let T := S.filter fun b => (U b).card = m
      by_cases ne : T.Nonempty
      · obtain ⟨b,hb⟩ := ne
        have hm : 321 ≤ m := (long b).trans_eq (mem_filter.mp hb).2
        refine le_trans ?_ (level r cn large m hm)
        calc
          _ ≤ ∑ _ ∈ T, (2*chance k)^m := by
            refine sum_le_sum fun a ha => ?_
            simpa only [(mem_filter.mp ha).2] using paid r (U a)
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (count m) (pow_nonneg pn _)
      · unfold T at ne
        rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
        positivity
    _ ≤ _ := by
      rw [← sum_mul]
      have h : ∑ m ∈ range N, ((1:ℝ)/2)^m ≤ 2 :=
        (geometric N).trans (sub_le_self _ (by positivity))
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ slack k/4)).trans_eq
        (by ring)

theorem guarantee (r : Ready k) (cn : 0 ≤ C) (large : 2*C ≤ k)
    (U : B → Finset I) (long : ∀ b, 321 ≤ (U b).card)
    (count : ∀ i m,
      (((univ.filter fun b => i ∈ U b).filter fun b => (U b).card = m).card : ℝ)
        ≤ (C*k^28)^m) :
    Guaranteed (Coins.coins I (chance k)) (fun _ => slack k) (fun _ => slack k/2)
      (fun x => ∀ b, ¬ present (U b) x) := by
  refine ⟨B,inferInstance,U,fun b => present (U b),?_,?_,?_,fun _ h => h⟩
  · intro b x y same
    constructor
    · exact fun h i hi => (same i hi).symm.trans (h i hi)
    · exact fun h i hi => (same i hi).trans (h i hi)
  · intro b
    exact card_pos.mp (lt_of_lt_of_le (by decide) (long b))
  · exact fun i => total r cn large U long i (count i)

end VTHam.Layers.Sampling.Records
end
end

section
/-!
# A4. Restoring the two missing endpoint colours

At each end, the exceptional tuples are charged to the three successive
differences of the binary function. Only the first difference requires
the row bound on a given colour of the middle walk.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation VT73.Sample
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples
variable {V I : Type} [Fintype V] {Q : I → Type}
  {m : ℕ} {B k δ : ℝ} {R P : Weight V}

def collision (h : V → Fin m) (v w a : V) : ℝ :=
  if h a = h w ∧ h a ≠ h v then 1 else 0

lemma collision_nn (h : V → Fin m) (v w a : V) : 0 ≤ collision h v w a := by
  unfold collision
  split <;> norm_num

def erased (h : V → Fin m) (H : V → V → ℝ) (R : Weight V) (F : V → ℝ) :=
  ∑ v, ∑ w, H v w *
    (∑ a, R.w v a * collision h v w a * (∑ b, R.w w b * gap F a b))

def Sparse (h : V → Fin m) (H : V → V → ℝ) (δ : ℝ) :=
  ∀ v a, ∑ w, H v w * collision h v w a ≤ δ

theorem erased_le (h : V → Fin m) (H : V → V → ℝ) (R : Weight V)
    {F : V → ℝ} (bin : Binary F) (dn : 0 ≤ δ) (nn : ∀ v w, 0 ≤ H v w)
    (col : ∀ w, ∑ v, H v w ≤ B) (sparse : Sparse h H δ)
    (light : ∀ v w, ∑ a, R.w v a * collision h v w a ≤ δ) :
    erased h H R F ≤
      δ*(2*R.energy F + (∑ v, ∑ w, H v w * gap F v w) + B*(2*R.energy F)) := by
  let e (w) := |F w - R.avg F w|
  have en (w) : 0 ≤ e w := abs_nonneg _
  have eq : (∑ w, e w) = 2*R.energy F := R.gap_binary bin
  have a1 (a w : V) : ∑ b, R.w w b * gap F a b ≤ gap F a w + e w := by
    unfold e
    rw [Extension.point_error R bin w]
    calc
      _ ≤ ∑ b, R.w w b * (gap F a w + gap F w b) := sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (R.nn _ _)
      _ = _ := by simp only [gap,mul_add,sum_add_distrib,← sum_mul,R.stochastic,one_mul]
  let t (v w : V) := ∑ a, R.w v a * gap F v a * collision h v w a
  have a2 (v w : V) :
      (∑ a, R.w v a * collision h v w a * (∑ b, R.w w b * gap F a b)) ≤
        t v w + δ * (gap F v w + e w) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (light v w)
      (add_nonneg (gap_nn _ _ _) (en w))))
    unfold t
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have g := (a1 a w).trans (add_le_add
      (show gap F a w ≤ gap F v a + gap F v w by rw [gap_swap F v a]; exact abs_sub_le _ _ _)
      le_rfl)
    exact (mul_le_mul_of_nonneg_left g (mul_nonneg (R.nn _ _) (collision_nn _ _ _ _))).trans_eq
      (by ring)
  have left : (∑ v, ∑ w, H v w * t v w) ≤ δ*(2*R.energy F) := by
    rw [← eq,mul_comm δ,Finset.sum_mul]
    refine sum_le_sum fun v _ => ?_
    unfold t e
    rw [Extension.point_error R bin v]
    rw [sum_mul]
    simp only [Finset.mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sparse v a)
      (mul_nonneg (R.nn v a) (gap_nn F v a)))
    rw [Finset.mul_sum]
    exact sum_le_sum fun w _ => le_of_eq (by unfold gap; ring)
  have right : (∑ v, ∑ w, H v w * e w) ≤ B*(2*R.energy F) := by
    rw [← eq,sum_comm,Finset.mul_sum]
    exact sum_le_sum fun w _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (col w) (en w)
  refine le_trans (sum_le_sum fun v _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (a2 v w) (nn v w)) ?_
  simp only [mul_add, mul_left_comm (H _ _) δ, sum_add_distrib,← Finset.mul_sum]
  linarith only [left,mul_le_mul_of_nonneg_left right dn]

namespace Data
variable (S : Data Q m R P B)

def lost (a : Quad V) :=
  collision S.hue a.1.1 a.1.2 a.2.1 + collision S.hue a.1.2 a.1.1 a.2.2

lemma lost_nn (a : Quad V) : 0 ≤ S.lost a :=
  add_nonneg (collision_nn _ _ _ _) (collision_nn _ _ _ _)

lemma lost_eq (F : V → ℝ) :
    (∑ a, S.weight a * S.lost a * gap F a.2.1 a.2.2) =
      erased S.hue S.H R F + erased S.hue (fun v w => S.H w v) R F := by
  simp only [weight,lost,Fintype.sum_prod_type,mul_add,add_mul,sum_add_distrib,erased]
  congr 1
  · simp only [Finset.mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  · rw [sum_comm]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [gap_swap F a b]
    ring

lemma light (color : 2/(m:ℝ) ≤ δ) (v w : V) :
    ∑ a, R.w v a * collision S.hue v w a ≤ δ := by
  have c := S.colors v (S.hue w)
  rw [Fintype.card_fin] at c
  refine le_trans (sum_le_sum fun a _ => ?_) (c.trans color)
  change R.w v a * collision S.hue v w a ≤ @ite ℝ (S.hue a = S.hue w) (Classical.propDecidable _) (R.w v a) 0
  unfold collision
  split_ifs <;> simp_all only [mul_one,mul_zero,le_refl,R.nn] <;> tauto

structure Separated (S : Data Q m R P B) (δ : ℝ) : Prop where
  light : 2/(m:ℝ) ≤ δ
  forward : Sparse S.hue S.H δ
  backward : Sparse S.hue (fun v w => S.H w v) δ

variable {S}
lemma Separated.cost (z : S.Separated δ) {F : V → ℝ} (bin : Binary F) :
    (∑ a, S.weight a * S.lost a * gap F a.2.1 a.2.2) ≤
      2*δ*((4+5*B)*P.energy F) := by
  have dn := (by positivity : 0 ≤ 2/(m:ℝ)).trans z.light
  have le (H : V → V → ℝ) (nn : ∀ v w, 0 ≤ H v w)
      (col : ∀ w, ∑ v, H v w ≤ B) (sparse : Sparse S.hue H δ)
      (cost : ∑ v, ∑ w, H v w * gap F v w ≤ B*P.energy F) :
      erased S.hue H R F ≤ δ*((4+5*B)*P.energy F) := by
    refine (erased_le _ _ _ bin dn nn col sparse (S.light z.light)).trans
      (mul_le_mul_of_nonneg_left ?_ dn)
    linarith only [S.compare F,cost,mul_le_mul_of_nonneg_left (S.compare F) S.pos.le]
  rw [S.lost_eq,two_mul,add_mul]
  refine add_le_add (le _ S.nn S.col z.forward (S.cost _ bin))
    (le _ (fun v w => S.nn w v) S.row z.backward ?_)
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (S.cost _ bin)
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [gap_swap]


section Walk

variable (S : Data Q m R P B)

lemma sparse (W : Weight V) {μ : ℝ} (mn : 0 ≤ μ) (ms : μ ≤ 1/2)
    (aux : ∀ v w, S.hue v ≠ S.hue w → S.H v w ≤ (Metric.mix R W mn ms).w v w)
    (same : P = Metric.mix R W mn ms) : S.Separated (2/(m:ℝ)+μ) := by
  have h (J : V → V → ℝ) (point : ∀ v w, S.hue v ≠ S.hue w → J v w ≤ P.w v w) :
      Sparse S.hue J (2/(m:ℝ)+μ) := by
    intro v a
    have c := S.colors v (S.hue a)
    rw [Fintype.card_fin] at c
    have w : (∑ b, μ * W.w v b) = μ := by rw [← Finset.mul_sum,W.stochastic,mul_one]
    refine le_trans ?_ (add_le_add c w.le)
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    change J v b * collision S.hue v b a ≤
      (@ite ℝ (S.hue b = S.hue a) (Classical.propDecidable _) (R.w v b) 0) + μ*W.w v b
    have ew := mul_nonneg mn (W.nn v b)
    unfold collision
    split
    · rename_i hit
      rw [mul_one,if_pos hit.1.symm]
      refine (point v b (fun e => hit.2 (hit.1.trans e.symm))).trans ?_
      rw [same]
      change (1-μ)*R.w v b + μ*W.w v b ≤ _
      linarith only [mul_nonneg mn (R.nn v b)]
    rw [mul_zero]
    exact add_nonneg (by split; exact R.nn v b; exact le_rfl) ew
  have le (v w) (ne : S.hue v ≠ S.hue w) : S.H v w ≤ P.w v w :=
    (aux _ _ ne).trans_eq (by rw [same])
  exact ⟨le_add_of_nonneg_right mn,h _ le,h _ (fun v w ne =>
    (le w v ne.symm).trans_eq (P.symm _ _))⟩

end Walk

end Data
end VTHam.Layers.Triples
end
end

section
/-!
# A4. Checking the scale for physical walks
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73

namespace VTHam.Layers.Triples.Data
open Sampling

variable {V I : Type} [Fintype V] {Q : I → Type}
  {m : ℕ} {B k : ℝ} {R P : Weight V}
  {S : Data Q m R P B} {G : SimpleGraph V} {d μ : ℝ}

structure Scale (B k d μ : ℝ) (m : ℕ) : Prop where
  ready : ReadyFor (16*B*B) k
  colors : (m:ℝ) = k^2
  bound : 4*(B*B) ≤ k^2
  growth : k^9 ≤ d
  polynomial : d ≤ k^10
  smoothing : (B+2)^2 * (54/(μ*d)) ≤ 1/k^2

structure Placed (S : Data Q m R P B) (G : SimpleGraph V) (d : ℝ) : Prop where
  cap : ∀ v w, S.H v w ≤ 1
  floor : ∀ v w, 0 < S.H v w → 1/(2*d) ≤ S.H v w
  near : ∀ v w, 0 < S.H v w → ∃ q : G.Walk v w, (q.length:ℝ) ≤ B

lemma arcs (u : Metric.Uniform G R d) (a : Quad V) (h : 0 < S.weight a) :
    0 < S.H a.1.1 a.1.2 ∧ G.Adj a.1.1 a.2.1 ∧ G.Adj a.1.2 a.2.2 := by
  unfold weight at h
  have nz := mul_ne_zero_iff.mp h.ne'
  have nz' := mul_ne_zero_iff.mp nz.2
  exact ⟨lt_of_le_of_ne (S.nn _ _) (Ne.symm nz.1),
    of_not_not fun no => nz'.1 (u.supp _ _ no),
    of_not_not fun no => nz'.2 (u.supp _ _ no)⟩

theorem Placed.sized (z : S.Placed G d) (u : Smoothing G R P d μ)
    (s : Scale B k d μ m) : S.Sized k := by
  have kp : 0 < k := by linarith only [s.ready.big]
  have one : 1 ≤ k := by linarith only [s.ready.big]
  have dp := u.uniform.pos
  have lower : 2*d^3 ≤ k^35 := by
    have two : 2 ≤ k^5 :=
      (show 2 ≤ k by linarith only [s.ready.big]).trans (le_self_pow₀ one (by norm_num))
    calc
      _ ≤ k^5*(k^10)^3 := mul_le_mul two
        (pow_le_pow_left₀ dp.le s.polynomial _) (by positivity) (by positivity)
      _ = _ := by ring
  have upper : k^3 ≤ d^2 := by
    calc
      _ ≤ k^18 := pow_le_pow_right₀ one (by norm_num)
      _ = (k^9)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) s.growth _
  refine ⟨s.ready,s.colors,s.bound,?_,?_,?_⟩
  · intro a ha
    obtain ⟨h,hx,hy⟩ := arcs u.uniform a ha
    rw [weight,u.uniform.edge _ _ hx,u.uniform.edge _ _ hy]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (z.floor _ _ h) (by positivity)) (by positivity))
    field_simp
    exact lower
  · intro a
    unfold weight
    have h := mul_le_mul (u.uniform.cap a.1.1 a.2.1) (u.uniform.cap a.1.2 a.2.2)
      (R.nn _ _) (by positivity)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (z.cap a.1.1 a.1.2) h (mul_nonneg (R.nn _ _) (R.nn _ _)) one_pos.le)
      (by positivity : 0 ≤ k^3)).trans ?_
    field_simp
    exact upper
  · intro a ha f
    obtain ⟨h,hx,hy⟩ := arcs u.uniform a ha
    obtain ⟨q,len⟩ := z.near _ _ h
    let w := (SimpleGraph.Walk.cons hx.symm q).concat hy
    have short : (w.length:ℝ) ≤ B+2 := by
      simp only [w,SimpleGraph.Walk.length_concat,SimpleGraph.Walk.length_cons,
        Nat.cast_add,Nat.cast_one]
      linarith only [len]
    refine (u.along w f).trans (mul_le_mul_of_nonneg_right
      (le_trans ?_ s.smoothing) (P.energy_nonneg _))
    have mp := u.pos
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) short _)
      (by positivity)


open Filter

def rank (d : ℝ) := ⌈d^((1:ℝ)/10)⌉₊

theorem rank_grows : Tendsto (fun d : ℝ => (rank d:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _)
    (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num))

theorem scale_eventually (bp : 0 < B) (mp : 0 < μ) :
    ∀ᶠ d : ℝ in atTop, Scale B (rank d:ℝ) d μ (rank d ^ 2) := by
  have grow : Tendsto (fun d : ℝ => d^((1:ℝ)/10)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    rank_grows.eventually (eventually_readyFor (show 0 < 16*B*B by positivity)),
    grow.eventually (eventually_ge_atTop 512),
    rank_grows.eventually (eventually_ge_atTop (2*B)),
    rank_grows.eventually (eventually_ge_atTop ((B+2)^2*54/μ))] with d dp r big room margin
  let x := d^((1:ℝ)/10)
  have xp : 0 < x := by unfold x; positivity
  have xp1 : 1 ≤ x := by change 512 ≤ x at big; linarith only [big]
  have id : x ^ 10 = d := by
    unfold x
    rw [← Real.rpow_mul_natCast dp.le]
    norm_num
  have kb : (rank d:ℝ) ≤ 2*x :=
    (show (rank d:ℝ) < x + 1 from Nat.ceil_lt_add_one xp.le).le.trans
      (by linarith only [xp1])
  have low : (rank d:ℝ)^9 ≤ d := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) kb 9).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show (2:ℝ)^9 ≤ x by
      norm_num; exact big) (by positivity : 0 ≤ x^9)).trans_eq
        ((pow_succ' x 9).symm.trans id)
  refine ⟨r,by norm_cast,?_,low,?_,?_⟩
  · have h := pow_le_pow_left₀ (by positivity) room 2
    linarith only [h]
  · exact id.symm.trans_le (pow_le_pow_left₀ xp.le (Nat.le_ceil x) 10)
  · have h1 := (div_le_iff₀ mp).mp margin
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (rank d:ℝ))
    have h3 := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ r.toReady.one (show (3:ℕ) ≤ 9 by decide)).trans low) mp.le
    have kp : 0 < (rank d:ℝ) := r.toReady.pos
    field_simp
    <;> linarith only [h2,h3]

end VTHam.Layers.Triples.Data
end
end

section
/-!
# A6. Applying the increasing-cut estimate to a sampled internal graph

All costs use the same extension. In particular, for an augmented matching
with external copies the extension may be chosen before the values on
these copies are known.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Layers.Sampling.Choice
open VTHam.Layers.Extension

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R P : Weight V} {d μ τ k p e : ℝ} {σ x y : V → ℝ} {U : Finset V}
  {H : Smoothing G R P d μ}

def base (P : Weight V) (U : Finset V) (σ : V → ℝ) (p : ℝ) (i : ↥(arcs P U σ)) :=
  raw P U σ i / p

lemma base_nn (P : Weight V) (U : Finset V) (σ : V → ℝ) (pp : 0 < p)
    (i : ↥(arcs P U σ)) : 0 ≤ base P U σ p i :=
  div_nonneg (arc_pos _).le pp.le

variable (a : Choice H τ)

lemma base_energy (s : Sides P σ) (pp : 0 < p) (bin : Binary x) :
    variation P U U x = 2*p*(a.frame U σ).edges.energy (base P U σ p) x := by
  have h := arc_energy s U bin
  rw [inside] at h
  refine h.symm.trans ?_
  rw [mul_assoc]
  congr 1
  rw [Orientation.energy,Orientation.energy,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,base,mul_div_cancel₀ _ pp.ne']
  rfl

lemma base_signed (s : Sides P σ) (p : ℝ) (F : V → ℝ) :
    (a.frame U σ).signed (base P U σ p) F = weighted P σ U p F := by
  have pair := (ori P U σ).pair (raw P U σ) (Ten.Layers.restrict U F)
  simp only [Orientation.div_mass _ (arc_shores s U),arc_mass s U] at pair
  calc
    _ = (∑ i, raw P U σ i *
          (ori P U σ).grad (Ten.Layers.restrict U F) i) / p := by
        rw [Frame.signed,Finset.sum_div]
        exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ = _ := by
      rw [← pair,weighted,Finset.sum_div,Finset.sum_subtype U (fun _ => Iff.rfl)]
      refine sum_congr rfl fun i _ => ?_
      unfold Ten.Layers.restrict
      ring

omit [Fintype V] in
lemma restrict_eq {S : Finset V} {f g : V → ℝ} (h : ∀ v ∈ S, f v = g v) :
    Ten.Layers.restrict S f = Ten.Layers.restrict S g := funext fun i => h i i.property

lemma base_ext (s : Sides P σ) (h : Receiver P U x y p e) :
    (a.frame U σ).edges.energy (base P U σ p) (extend U x y) = e := by
  have pp := h.pos
  have first : (a.frame U σ).edges.energy (base P U σ p) x = e := by
    apply (mul_left_cancel₀ (by positivity : 2*p ≠ 0))
    exact (a.base_energy s pp h.bin).symm.trans h.energy
  refine Eq.trans ?_ first
  change (ori P U σ).energy _ (Ten.Layers.restrict U (extend U x y)) =
    (ori P U σ).energy _ (Ten.Layers.restrict U x)
  rw [restrict_eq (f := extend U x y) (g := x) (fun _ hv => by simp [extend,hv])]

lemma base_grade (s : Sides P σ) (h : Receiver P U x y p e)
    (up : Upper P U x y U univ p 1) (rate : τ ≤ p) :
    (a.frame U σ).grade (base P U σ p) (extend U x y) ≤ 15265*e := by
  refine (a.allowance _ _).trans ?_
  have eq : (ori P U σ).energy (base P U σ p) (Ten.Layers.restrict U (extend U x y)) = e :=
    a.base_ext s h
  rw [eq]
  exact h.penalty H.lower up rate

lemma base_margin (s : Sides P σ) (h : Receiver P U x y p e)
    (near : ∀ v ∈ U, |1-P.mass v U/p| ≤ 1/64) (test : Tested P σ U x y p) :
    Extension.signed σ U x ≤
      (a.frame U σ).signed (base P U σ p) (extend U x y) + e/4 := by
  rw [a.base_signed s]
  have eq : weighted P σ U p (extend U x y) = weighted P σ U p x :=
    sum_congr rfl fun v hv => by simp [extend,hv]
  rw [eq]
  exact h.margin s.abs near test

lemma live_edge (s : Sides P σ) (z : ↥(arcs P U σ) → Bool)
    {i : ↥(arcs P U σ)} (nz : normalized k z i ≠ 0) :
    (graph z s).Adj i.val.1 i.val.2 := by
  have live : kept z i = 1 := (is_binary z i).resolve_left
    (fun dead => nz (by simp [normalized,dead]))
  have no := reverse_absent s i.property
  change entry z i.val.1 i.val.2 = 1
  simp [entry,oriented,i.property,no,live]

/-- The graph relation is restricted to the whole receiving layer. -/
def localGraph (s : Sides P σ) (z : ↥(arcs P U σ) → Bool) : SimpleGraph ↥U :=
  (graph z s).induce (U : Set V)

lemma local_side (s : Sides P σ) (z : ↥(arcs P U σ) → Bool) {u v : ↥U}
    (adj : (localGraph s z).Adj u v) : σ u = -σ v := by
  by_contra ne
  have out : (u.val,v.val) ∉ arcs P U σ :=
    fun f => ne (s.opposite _ _ (mem_filter.mp f).2.2)
  have rev : (v.val,u.val) ∉ arcs P U σ := by
    intro f
    have eq := s.opposite v u (mem_filter.mp f).2.2
    exact ne (by linarith only [eq])
  change entry z u v = 1 at adj
  simp [entry,oriented,out,rev] at adj

theorem internalGap (s : Sides P σ)
    (h : Receiver P U x y p e)
    (near : ∀ v ∈ U, |1-P.mass v U/p| ≤ 1/64)
    (test : Tested P σ U x y p) (up : Upper P U x y U univ p 1)
    (rate : τ ≤ p) (kp : 0 < k) (small : quarter k*15265 ≤ 1/8)
    (z : ↥(arcs P U σ) → Bool)
    (ok : (a.frame U σ).Controls (base P U σ p) (normalized k z) (quarter k))
    (inc : Hall.Increasing (localGraph s z) (Ten.Layers.restrict U σ) (Ten.Layers.restrict U x)) :
    Extension.signed σ U x ≤ -e/2 := by
  let F := extend U x y
  have eq := a.base_ext s h
  have nondec (i) (nz : normalized k z i ≠ 0) :
      F ((a.frame U σ).edges.tail i) ≤ F ((a.frame U σ).edges.head i) := by
    have edge := live_edge s z nz
    have b : x i.val.1 ≤ x i.val.2 :=
      inc (x := ⟨i.val.1,(arc_data i).1.1⟩) (y := ⟨i.val.2,(arc_data i).1.2⟩)
        edge (arc_data i).2.1
    change F i.val.1 ≤ F i.val.2
    simpa [F,extend,(arc_data i).1.1,(arc_data i).1.2] using b
  have price := a.base_grade s h up rate
  have margin := a.base_margin s h near test
  rw [← eq] at price margin ⊢
  exact (a.frame U σ).gap ok (extend_binary h.bin) (base_nn _ _ _ h.pos) nondec
    (quarter_pos kp).le small price margin

end VTHam.Layers.Sampling.Choice
end
end

section
/-!
The geometric-series estimate receives the actual set of distinct
labelled inputs. Different traversals with the same support produce
only one test.
-/
noncomputable section
open Set
open scoped Classical
open VT73 VT73.Nine
open VT73.Simplified VT73.Selection VT73.Sample

namespace VTHam.Records.Network
open VTHam.Layers VTHam.Layers.Sampling
variable {V W : Type} [Finite V] [Fintype W] {N : Network V W}
    {R : ℕ → V → V → Prop} {t C m l u : ℕ}

/-- The interval of forbidden lengths is fixed before the last draw.
There is no condition on pairs outside this interval. -/
structure Assumptions (N : Network V W) (R : ℕ → V → V → Prop) (t C m l u : ℕ) : Prop where
  low : 321 ≤ l
  pos : 0 < t
  constant : 0 < C
  large : 2 * factor C ≤ t
  degree : ∀ x, (N.inc x).ncard ≤ C*t^32
  fixed : ∀ x, (N.fixed.neighborSet x).ncard ≤ C
  sparse : ∀ Z : Set V, Z.ncard ≤ m → (N.internal Z).ncard ≤ C*t^24*Z.ncard
  sym : ∀ r, l ≤ r → r ≤ u → ∀ ⦃x y⦄, R r x y → R r y x
  partners : ∀ r, l ≤ r → r ≤ u → ∀ x, {y | R r x y}.ncard ≤ 2^r
  room : ∀ r, l ≤ r → r ≤ u → (5*(C*t^32))^(3*r+1)*2^r ≤ m

def tests (N : Network V W) (R : ℕ → V → V → Prop) (l u : ℕ) : Set (Set W) :=
  {U | l ≤ U.ncard ∧ U.ncard ≤ u ∧ N.Bad (R U.ncard) U}

def inputs (b : N.tests R l u) : Finset W := b.val.toFinite.toFinset

omit [Finite V] in
@[simp] lemma mem_inputs (b : N.tests R l u) (w) : w ∈ inputs b ↔ w ∈ b.val :=
  Set.Finite.mem_toFinset _

omit [Finite V] in
@[simp] lemma size_inputs (b : N.tests R l u) : (inputs b).card = b.val.ncard := by
  exact (Set.ncard_eq_toFinset_card b.val).symm

variable (P : Assumptions N R t C m l u)

include P in
theorem through_input (w : W) (r : ℕ) :
    ((Finset.univ.filter (fun b : N.tests R l u ↦ w ∈ inputs b)).filter
      (fun b ↦ (inputs b).card = r)).card ≤ (factor C * t^28)^r := by
  let F := (Finset.univ.filter (fun b : N.tests R l u ↦ w ∈ inputs b)).filter
      (fun b ↦ (inputs b).card = r)
  change F.card ≤ _
  have hit (b : N.tests R l u) (h : b ∈ F) : w ∈ b.val ∧ b.val.ncard = r := by
    simpa [F] using h
  by_cases hf : F.Nonempty
  · obtain ⟨b,hb⟩ := hf
    have hr := (hit b hb).2
    have lo := b.property.1
    have hi := b.property.2.1
    rw [hr] at lo hi
    have sub : Subtype.val '' (F : Set (N.tests R l u)) ⊆ N.atInput (R r) w r := by
      rintro _ ⟨c,hc,rfl⟩
      obtain ⟨h,e⟩ := hit c hc
      exact ⟨h,e,by rw [← e]; exact c.property.2.2⟩
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at le
    have positive : 0 < r := lt_of_lt_of_le (by decide : 0 < 321) (P.low.trans lo)
    exact le.trans (record_count w positive (P.sym _ lo hi) P.pos P.constant
      P.fixed (P.partners _ lo hi) P.degree P.sparse (P.room _ lo hi))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf]
    exact Nat.zero_le _

def Clean (N : Network V W) (R : ℕ → V → V → Prop) (l u : ℕ) (x : W → Bool) : Prop :=
  ∀ b : N.tests R l u, ¬ Sampling.Records.present (inputs b) x

include P in
theorem guarantee (ready : Ready (t : ℝ)) :
    Guaranteed (Coins.coins W (chance t)) (fun _ ↦ slack t) (fun _ ↦ slack t/2)
      (N.Clean R l u) := by
  refine Sampling.Records.guarantee ready
    (C := (factor C : ℝ)) (by positivity) (by exact_mod_cast P.large)
    (fun b : N.tests R l u ↦ inputs b) ?_ ?_
  · intro b
    rw [size_inputs]
    exact P.low.trans b.property.1
  · intro w r
    exact_mod_cast through_input P w r

omit [Finite V] in
theorem Clean.excludes {x : W → Bool} (h : N.Clean R l u x)
    {a b : V} {S : Set W} {n : ℕ}
    (run : N.Trace (fun _ _ ↦ False) a b n 0 S) (length : n ≤ 3*S.ncard)
    (lo : l ≤ S.ncard) (hi : S.ncard ≤ u) (used : ∀ i ∈ S, x i = true) :
    ¬R S.ncard b a := by
  intro he
  let e : N.tests R l u := ⟨S,lo,hi,a,b,n,he,run,length⟩
  exact h e (fun i hi ↦ used i ((mem_inputs e _).mp hi))

open VT73.Orientation

/-- The actual simultaneous last round. The vertex and layer index
types for the test frames need not be the types of the labelled
inputs or their endpoints. -/
theorem choose {A K : Type} [Fintype A] [Fintype K] (X : K → Type)
    [∀ j, Fintype (X j)] (F : ∀ j, Frame A (X j)) (w : ∀ j, X j → ℝ)
    (S : ∀ j, Finset (X j)) (ready : Ready (t : ℝ))
    (d : ∀ j, (F j).Deferred (w j) t (S j))
    (G : Network V (Σ j, ↥(S j))) (h : G.Assumptions R t C m l u) :
    ∃ x, G.Clean R l u x ∧ ∀ j, (F j).Controls (w j)
      (normalized t (keep (S j) (fun i ↦ x ⟨j,i⟩))) (quarter t) :=
  Sampling.finish X F w S ready d _ (guarantee h ready)

#print axioms choose
end VTHam.Records.Network
end
end

section
/-!
# A4. The full three-step test after restoring colours and normalizing
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation VT73.Sample
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples.Data
open Extension Sampling

variable {V I : Type} [Fintype V] [Fintype I] {Q : I → Type} [∀ i, Fintype (Q i)]
  {m : ℕ} {B k δ ε p : ℝ} {R P : Weight V}
  (S : Data Q m R P B)
  (law : (i : I) → Q i → ℝ) (x : ∀ i, Q i)

def off (a : Quad V) := S.hue a.2.1 ≠ S.hue a.1.1 ∧ S.hue a.2.2 ≠ S.hue a.1.2

def full (F : V → ℝ) :=
  ∑ a, if S.off a then S.weight a * S.term law x F a else 0

def shift (v w : V) := S.obs v w x - E law (S.obs v w)

lemma shift_le (hp : ∀ i, law i ∈ laws (Q i)) (v w : V) :
    |S.shift law x v w| ≤ 2 := by
  have a := E_le hp (f := S.obs v w) (g := fun _ => 1)
    (fun y => (abs_le.mp (S.range _ _ y)).2)
  have b := E_le hp (f := fun _ => -1) (g := S.obs v w)
    (fun y => (abs_le.mp (S.range _ _ y)).1)
  rw [E_const hp] at a b
  rw [shift,abs_le]
  exact ⟨by linarith only [a,(abs_le.mp (S.range v w x)).1],
    by linarith only [b,(abs_le.mp (S.range v w x)).2]⟩

lemma term_le (hp : ∀ i, law i ∈ laws (Q i)) (F : V → ℝ) (a : Quad V) :
    |S.term law x F a| ≤ gap F a.2.1 a.2.2 * 2 := by
  unfold term
  split
  · rw [abs_mul,abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
      (S.shift_le law x hp _ _) (abs_nonneg _) (abs_nonneg _)
  rw [abs_zero]
  exact mul_nonneg (gap_nn _ _ _) (by norm_num)

lemma off_lost (a : Quad V) (yes : S.off a) (no : ¬ S.clean a) : 1 ≤ S.lost a := by
  by_cases b : S.hue a.2.1 = S.hue a.1.2
  · exact le_add_of_le_of_nonneg
      (by simp [collision,b,show S.hue a.1.2 ≠ S.hue a.1.1 from b ▸ yes.1])
      (collision_nn _ _ _ _)
  have t : S.hue a.2.2 = S.hue a.1.1 := by
    by_contra n
    exact no ⟨⟨yes.1,b⟩,n,yes.2⟩
  exact le_add_of_nonneg_of_le (collision_nn _ _ _ _)
    (by simp [collision,t,show S.hue a.1.1 ≠ S.hue a.1.2 from t ▸ yes.2])

variable {S}
lemma Separated.restore (z : S.Separated δ) (hp : ∀ i, law i ∈ laws (Q i))
    {F : V → ℝ} (bin : Binary F) :
    |S.full law x F - S.total law x F| ≤ 4*δ*((4+5*B)*P.energy F) := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (z.cost bin)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [full,total,← sum_sub_distrib,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have nonneg := mul_nonneg (mul_nonneg (mul_nonneg (S.weight_nn a) (S.lost_nn a))
    (gap_nn F a.2.1 a.2.2)) (by norm_num : (0:ℝ) ≤ 2)
  by_cases good : S.clean a
  · rw [if_pos (show S.off a from ⟨good.1.1,good.2.2⟩),if_pos good,sub_self,abs_zero]
    exact nonneg
  rw [if_neg good,sub_zero]
  by_cases ok : S.off a
  · rw [if_pos ok,abs_mul,abs_of_nonneg (S.weight_nn _),mul_assoc _ (gap F _ _) 2]
    exact mul_le_mul (le_mul_of_one_le_right (S.weight_nn _) (S.off_lost _ ok good))
      (S.term_le law x hp F a) (abs_nonneg _) (mul_nonneg (S.weight_nn _) (S.lost_nn _))
  rw [if_neg ok,abs_zero]
  exact nonneg

def screened (R : Weight V) (h : V → Fin m) (v a : V) : ℝ :=
  if h a ≠ h v then R.w v a else 0

variable (S : Data Q m R P B)

def OpenOn (U : Finset V) := ∀ a b, S.take a b x ↔ a ∈ U ∧ b ∈ U

def supplyAt (U : Finset V) (v : V) := density (screened R S.hue) U v

def scaled (U : Finset V) (p : ℝ) (a : Quad V) :=
  p^2 / (S.supplyAt U a.1.1 * S.supplyAt U a.1.2)

def paid (U : Finset V) (p : ℝ) (F : V → ℝ) :=
  ∑ a, if S.off a then S.scaled U p a * (S.weight a * S.term law x F a) else 0

def statistic (y : V → ℝ) :=
  ∑ v, ∑ w, S.H v w * S.shift law x v w * (y v * (1-y w))

variable {S x} {U : Finset V}

lemma paid_eq (gate : S.OpenOn x U)
    (sup : Local (screened R S.hue) U R p)
    {F : V → ℝ} (bin : Binary F) :
    S.paid law x U p F = p^2 * S.statistic law x (fraction (screened R S.hue) U F) := by
  let A := screened R S.hue
  have diff (w : V) : 1 - fraction A U F w =
      (∑ b ∈ U, A w b * (1 - F b)) / S.supplyAt U w := by
    have h : S.supplyAt U w ≠ 0 := (sup.positive w).ne'
    change 1 - (∑ b ∈ U, A w b * F b) / S.supplyAt U w = _
    simp only [mul_sub,mul_one,sum_sub_distrib,sub_div]
    rw [show (∑ b ∈ U, A w b) = S.supplyAt U w by rfl,div_self h]
  simp only [paid,Fintype.sum_prod_type,statistic,Finset.mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [diff]
  change _ = p^2 * (S.H v w * S.shift law x v w *
    (((∑ a ∈ U, A v a * F a) / S.supplyAt U v) *
      ((∑ b ∈ U, A w b * (1 - F b)) / S.supplyAt U w)))
  have expand (f g : V → ℝ) (c d e : ℝ) :
      c * (((∑ a ∈ U, f a) / d) * ((∑ b ∈ U, g b) / e)) =
      ∑ a, ∑ b, if a ∈ U ∧ b ∈ U then c / (d*e) * (f a * g b) else 0 := by
    calc
      _ = c / (d*e) * ((∑ a ∈ U, f a) * (∑ b ∈ U, g b)) := by ring
      _ = ∑ a ∈ U, ∑ b ∈ U, c / (d*e) * (f a * g b) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = _ := by
        have eq : univ.filter (fun z => z ∈ U) = U := by ext; simp
        conv_lhs => rw [← eq,sum_filter]
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ U
        · simp only [ha,ite_true,true_and,← sum_filter,eq]
        simp [ha]
  rw [← mul_assoc,expand (fun a => A v a * F a) (fun b => A w b * (1 - F b))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have cut : max (F a - F b) 0 = F a*(1-F b) := by
    rcases bin a with l|l <;> rcases bin b with r|r <;> norm_num [l,r]
  simp only [off,weight,scaled,term,gate a b,shift,A,screened,cut]
  by_cases take : a ∈ U ∧ b ∈ U
  · by_cases left : S.hue a = S.hue v <;> by_cases right : S.hue b = S.hue w <;>
      simp [take,left,right] <;> ring
  simp [take]

lemma factor {u v : ℝ} (hp : 0 < p) (cap : p ≤ 1) (lo : p/2 ≤ u)
    (lo' : p/2 ≤ v) (up : u ≤ 1) (ne : |u-p| ≤ ε) (ne' : |v-p| ≤ ε) :
    |p^2 / (u*v) - 1| ≤ 8*ε/p^2 := by
  have upos := (half_pos hp).trans_le lo
  have vpos := (half_pos hp).trans_le lo'
  have en := (abs_nonneg _).trans ne
  have h : |p^2 - u*v| ≤ 2*ε := by
    rw [show p^2-u*v = -(u-p)*p+u*(-(v-p)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_neg,abs_of_pos hp,abs_of_pos upos,two_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) cap).trans ne)
      ((mul_le_of_le_one_left (abs_nonneg _) up).trans ne')
  rw [div_sub_one (mul_pos upos vpos).ne',abs_div,abs_of_pos (mul_pos upos vpos)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p),
    mul_le_mul_of_nonneg_left (mul_le_mul lo lo' (half_pos hp).le upos.le) en]

lemma paid_gap (hp : ∀ i, law i ∈ laws (Q i)) (sup : Local (screened R S.hue) U R p)
    (cap : p ≤ 1) (en : 0 ≤ ε) (near : ∀ v, |S.supplyAt U v-p| ≤ ε)
    (x : ∀ i, Q i) {F : V → ℝ} (bin : Binary F) :
    |S.paid law x U p F - S.full law x F| ≤
      (16*ε/p^2)*(9*B*P.energy F) := by
  have pp := sup.pos
  have small (a : Quad V) : |S.scaled U p a - 1| ≤ 8*ε/p^2 := by
    have m (v : V) : S.supplyAt U v ≤ 1 := by
      refine (sum_le_sum fun a _ => sup.below v a).trans ?_
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun b _ _ => R.nn v b)).trans_eq (R.stochastic v)
    exact factor pp cap (sup.supply _) (sup.supply _) (m _) (near _) (near _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.expanded_cost bin) (by positivity))
  rw [paid,full,← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  by_cases ok : S.off a
  · rw [if_pos ok,if_pos ok,← sub_one_mul,abs_mul,abs_mul,abs_of_nonneg (S.weight_nn _)]
    refine (mul_le_mul (small a) (mul_le_mul_of_nonneg_left (S.term_le law x hp F a)
      (S.weight_nn a)) (mul_nonneg (S.weight_nn _) (abs_nonneg _)) (by positivity)).trans_eq ?_
    ring
  rw [if_neg ok,if_neg ok,sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (S.weight_nn _) (gap_nn _ _ _))

def driftBound (B k δ ε p : ℝ) :=
  (quarter k * (9*B+288) + 4*δ*(4+5*B) + (16*ε/p^2)*(9*B))/p^2

def Pass (S : Data Q m R P B) (law : (i : I) → Q i → ℝ)
    (x : ∀ i, Q i) (U : Finset V) (D : ℝ) :=
  ∀ F, Binary F → |S.statistic law x (fraction (screened R S.hue) U F)| ≤ D*P.energy F

theorem restore (gate : S.OpenOn x U)
    (hp : ∀ i, law i ∈ laws (Q i)) (z : S.Separated δ)
    (sup : Local (screened R S.hue) U R p)
    (cap : p ≤ 1) (en : 0 ≤ ε) (near : ∀ v, |S.supplyAt U v-p| ≤ ε)
    (clean : ∀ F, Binary F → |S.total law x F| ≤ quarter k * ((9*B+288)*P.energy F)) :
    S.Pass law x U (driftBound B k δ ε p) := by
  intro F bin
  have pp := sup.pos
  have t := S.paid_gap law hp sup cap en near x bin
  have f := z.restore law x hp bin
  have le := (abs_sub_le (S.paid law x U p F) (S.full law x F) (S.total law x F)).trans
    (add_le_add t f)
  have last : |S.total law x F - 0| ≤ quarter k * ((9*B+288)*P.energy F) := by
    rw [sub_zero]; exact clean F bin
  have bound := (abs_sub_le (S.paid law x U p F) (S.total law x F) 0).trans
    (add_le_add le last)
  rw [sub_zero,paid_eq law gate sup bin,abs_mul,abs_of_nonneg (sq_nonneg _)] at bound
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pp)
  exact bound.trans_eq (by unfold driftBound; field_simp; ring)

end VTHam.Layers.Triples.Data
end
end

section
/-!
# A4. Local tests for colours and neighbour masses

The same budget applies to the regular walk and any normalized regular
subwalk meeting the entry bound. There is no estimate involving |V|.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Sample VT73.Orientation
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Rows
open Sampling

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]
  {Q : I → Type} [∀ i, Fintype (Q i)]
  {R : Weight V} {G : SimpleGraph V} {m d c : ℕ} {k : ℝ} {key : V → I}

lemma uniform_price {p : (i : I) → Q i → ℝ} {η : ℝ} {cost : I → ℝ}
    {good : (∀ i, Q i) → Prop} (h : Ensures p η cost good) :
    Guaranteed p (fun _ => η) cost good := by
  obtain ⟨J,fj,U,F,dep,ne,pay,sound⟩ := h
  refine ⟨J,fj,U,F,dep,ne,?_,sound⟩
  intro i
  refine le_trans (le_of_eq ?_) (pay i)
  unfold Sample.bill
  refine sum_congr rfl fun j _ => ?_
  have eq : 2 * (∑ _ ∈ U j, η) = 2 * η * (U j).card := by
    rw [sum_const,nsmul_eq_mul]
    ring
  simp only [Sample.fee,eq]

structure Size (k : ℝ) (m d : ℕ) : Prop where
  ready : Ready k
  large : 32 ≤ k
  dp : 0 < d
  blocks : (m:ℝ) ≤ k
  degree : (d:ℝ) ≤ k^10

namespace Size

variable (r : Size k m d)

lemma tolerance (r : Size k m d) :
    Tolerance d (1/k^8) (1/k^2) (slack k) (1024*log k) := by
  have kp := r.ready.pos
  have lp := r.ready.logpos
  refine ⟨r.dp,by positivity,by positivity,
    one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ r.ready.one) |>.trans_eq one_div_one,
    by positivity,r.ready.slack_bound.1.le,?_,?_⟩
  · have hi : (8192:ℝ) ≤ k^3 :=
      (show (8192:ℝ) ≤ 32^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) r.large 3)
    have le := mul_le_mul hi ((Real.log_le_sub_one_of_pos kp).trans (by linarith : k-1 ≤ k))
      lp.le (by positivity)
    field_simp
    <;> linarith only [le]
  · have one : 2 ≤ k := by linarith only [r.large]
    have le := (mul_le_mul one r.degree (by positivity) kp.le).trans
      (show k*k^10 ≤ k^320 by rw [← pow_succ']; exact pow_le_pow_right₀ r.ready.one (by decide))
    unfold slack
    field_simp
    <;> linarith only [le]

lemma price (r : Size k m d) (few : (c:ℝ) ≤ k^2) :
    (c:ℝ)*rowBill m d (1024*log k) ≤ 1/k^599 := by
  have kp := r.ready.pos
  have showExp : exp (-(1024*log k)) = 1/k^1024 := by
    rw [Real.exp_neg,one_div]
    congr 1
    rw [show (1024:ℝ) = ((1024:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log kp]
  have le : exp 1 ≤ k := (Real.exp_le_exp.mpr r.ready.logbig).trans_eq (Real.exp_log kp)
  have two : 2 ≤ k := by linarith only [r.large]
  rw [rowBill,showExp]
  refine le_trans (mul_le_mul few (mul_le_mul
    (mul_le_mul r.blocks r.degree (by positivity) kp.le)
    (mul_le_mul (mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ 1/k^1024)) le
      (by positivity) (by positivity)) (by positivity) (by positivity))
    (by positivity) (by positivity)) ?_
  field_simp
  <;> exact one_le_pow₀ r.ready.one

theorem family (r : Size k m d) (p : (i : I) → Q i → ℝ)
    (hp : ∀ i, p i ∈ laws (Q i)) (reg : Regular G d) (w : Metric.OnGraph G R)
    (bound : ∀ i, (fiber key i).card ≤ m) (tests : C → Sample.Tests Q V)
    (l : ∀ b, Ten.Layers.Local (tests b) key)
    {a : ℝ} (an : 0 ≤ a) (cap : ∀ x y, R.w x y ≤ a) (price : (m:ℝ)*a ≤ 1/k^8)
    (few : (Fintype.card C:ℝ) ≤ k^2) :
    Guaranteed p (fun _ => slack k) (fun _ => 1/k^599)
      (fun s => ∀ b x, |(tests b).err p (R.w x) s| < 1/k^2) := by
  have h := local_family r.tolerance hp reg w bound tests l an cap price
  exact (uniform_price h).weaken (fun _ => r.price few) (fun _ ok => ok)

open Ten.Layers.Shuffle

theorem coloring (r : Size k m d) (reg : Regular G d) (w : Metric.Uniform G R (d:ℝ))
    (bound : ∀ i, (fiber key i).card ≤ m)
    (high : k^9 ≤ (d:ℝ)) (base : C) (colors : (Fintype.card C:ℝ) = k^2) :
    ∃ f : I → C, Coloring R key f := by
  let X := fun _ : I => C
  have kp : 0 < k := by linarith only [r.large]
  have one : 1 ≤ k := by linarith only [r.large]
  have h : (m:ℝ) * (1 / (d:ℝ)) ≤ 1 / k^8 := by
    rw [mul_one_div,div_le_div_iff₀ w.pos (by positivity),one_mul]
    calc
      _ ≤ k * k^8 := mul_le_mul_of_nonneg_right r.blocks (by positivity)
      _ = k^9 := by ring
      _ ≤ _ := high
  have cert := r.family (law X) (valid X) reg w.supp bound (tint key base)
    (fun _ _ => rfl) (one_div_nonneg.mpr w.pos.le) w.cap h colors.le
  have small : 1 / k^599 ≤ slack k := by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by norm_num))
  obtain ⟨s,_,ok⟩ := chooseGuaranteed cert (valid X) (fun _ => r.ready.slack_bound.2)
    (fun _ => small)
  refine ⟨fun i => s i base, ?_⟩
  intro x a
  have e := ok a x
  rw [Tests.err,tint_mean,colors] at e
  have eq : (tint key base a).total (R.w x) s =
      ∑ y, if s (key y) base = a then R.w x y else 0 := by
    simp only [Tests.total,tint,sel,dye,mem_singleton,mul_ite,mul_one,mul_zero]
  rw [eq] at e
  rw [colors,show 2/k^2 = 1/k^2 + 1/k^2 by ring]
  exact (sub_lt_iff_lt_add.mp (abs_lt.mp e).2).le


theorem finColoring (r : Size k m d) (reg : Regular G d) (w : Metric.Uniform G R (d:ℝ))
    (bound : ∀ i, (fiber key i).card ≤ m)
    (high : k^9 ≤ (d:ℝ)) (colors : (c:ℝ) = k^2) :
    ∃ f : I → Fin c, Coloring R key f := by
  have cp : (0:ℝ) < c := by rw [colors]; exact sq_pos_of_pos r.ready.pos
  let base : Fin c := ⟨0,Nat.cast_pos.mp cp⟩
  exact r.coloring reg w bound high base (by rw [Fintype.card_fin,colors])

end Size
end VTHam.Layers.Rows
end
end

