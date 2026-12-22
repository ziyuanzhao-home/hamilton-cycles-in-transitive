/-
SPDX-License-Identifier: Apache-2.0
Some definitions and statement interfaces are adapted from the formalization
by Matija Bucić. See THIRD_PARTY.md for the source and the changes.
-/
import VTCommon.Carry
import VTCommon.Six
import VTHam.Columns.Near
import VTHam.Columns.Walk
import VTHam.Development.Estimates
import VTHam.Exits.Consecutive
import VTHam.Exits.Fifteen
import VTHam.Exits.GateRows
import VTHam.Exits.Phases
import VTHam.Join.Mates
import VTHam.Join.Panel
import VTHam.Join.Panels
import VTHam.Join.Realize
import VTHam.Join.Returns
import VTHam.Join.Stages
import VTHam.Join.Step
import VTHam.Layers.Paper
import VTHam.Target.Parity
import VTHam.Widths.Costs
import VTHam.Widths.Labels
import VTHam.Widths.Placement

section
/-!
# A6. Matching the entire receiver
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Layers.Sampling
open VTHam.Layers.Extension Choice

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {R P : Weight V} {d μ τ k p : ℝ} {σ : V → ℝ} {U : Finset V}
  {H : Smoothing G R P d μ}

structure Calibrated (P : Weight V) (σ : V → ℝ) (U : Finset V) (p : ℝ) : Prop where
  sides : Sides P σ
  pos : 0 < p
  balanced : ∑ v ∈ U, σ v = 0
  near : ∀ v ∈ U, |1-P.mass v U/p| ≤ 1/64
  inspect : ∀ x, Binary x → ∃ y e, Receiver P U x y p e ∧
    Tested P σ U x y p ∧ Upper P U x y U univ p 1

structure InternalSample (a : Choice H τ) (s : Calibrated P σ U p)
    (k : ℝ) (z : ↥(arcs P U σ) → Bool) : Prop where
  rate : τ ≤ p
  pos : 0 < k
  small : quarter k*15265 ≤ 1/8
  controls : (a.frame U σ).Controls (base P U σ p) (normalized k z) (quarter k)

namespace InternalSample

variable {a : Choice H τ} {s : Calibrated P σ U p}
  {z : ↥(arcs P U σ) → Bool} (h : InternalSample a s k z)

lemma balance (s : Calibrated P σ U p) : ∑ v : ↥U, σ v = 0 := by
  rw [← sum_subtype U (fun _ => Iff.rfl) σ,s.balanced]

include h

theorem gap {X : ↥U → ℝ} (bin : Binary X)
    (inc : Hall.Increasing (localGraph s.sides z) (Ten.Layers.restrict U σ) X) :
    ∃ y e, Receiver P U (pad U X) y p e ∧ Tested P σ U (pad U X) y p ∧
      Upper P U (pad U X) y U univ p 1 ∧ (∑ v : ↥U, σ v * X v) ≤ -e/2 := by
  obtain ⟨y,e,b,test,up⟩ := s.inspect (pad U X) (pad_binary bin)
  have ext : Ten.Layers.restrict U (pad U X) = X := funext fun i => pad_on X i
  have inc' : Hall.Increasing (localGraph s.sides z) (Ten.Layers.restrict U σ)
      (Ten.Layers.restrict U (pad U X)) := by rw [ext]; exact inc
  have le := a.internalGap s.sides b s.near test up h.rate h.pos h.small z h.controls inc'
  rw [Extension.signed,sum_subtype U (fun _ => Iff.rfl)] at le
  refine ⟨y,e,b,test,up,?_⟩
  simpa only [pad_on] using le

theorem valid : Hall.Valid (localGraph s.sides z) (Ten.Layers.restrict U σ) := by
  intro X bin inc
  obtain ⟨y,e,b,test,up,le⟩ := h.gap bin inc
  exact le.trans (by linarith only [b.nonneg])

theorem perfect : ∃ m : (localGraph s.sides z).Subgraph, m.IsPerfectMatching :=
  Hall.matching (fun v => s.sides.sign v) (fun _ _ edge => local_side s.sides z edge)
    (balance s) h.valid

end InternalSample

theorem sample_internal (a : Choice H τ) (s : Calibrated P σ U p)
    (rate : τ ≤ p) (ready : ∀ t : ℝ, k ≤ t → Ready t) (small : quarter k*15265 ≤ 1/8)
    (cap : (1/d+μ)/p ≤ 1/k) : ∃ z, InternalSample a s k z := by
  obtain ⟨z,_,ok⟩ := (a.frame U σ).sample_all ready (base P U σ p)
    (base_nn _ _ _ s.pos) (fun i => (div_le_div_of_nonneg_right
      (H.cap i.val.1 i.val.2) s.pos.le).trans cap)
  exact ⟨z,rate,(ready _ le_rfl).pos,small,ok⟩

end VTHam.Layers.Sampling
end
end

section
/-!
Discharge the length-dependent part of the final round. Only the
geometric ball estimate is needed for small r.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Columns
open Records

variable {X C V W : Type} [Finite V] [Fintype W] {F : Turns X C} {v : X → V}
    {N : Network V W} {J : SimpleGraph V} {t D a d m u : ℕ}

structure Capacity (N : Network V W) (t D m u : ℕ) : Prop where
  pos : 0 < t
  constant : 0 < D
  large : 2 * Network.factor D ≤ t
  degree : ∀ x, (N.inc x).ncard ≤ D*t^32
  fixed : ∀ x, (N.fixed.neighborSet x).ncard ≤ D
  sparse : ∀ Z : Set V, Z.ncard ≤ m → (N.internal Z).ncard ≤ D*t^24*Z.ncard
  room : (5*(D*t^32))^(3*u+1)*2^u ≤ m

theorem Capacity.tests (h : Capacity N t D m u) (hd : 321 ≤ d)
    (ha : 0 < a) (thin : F.Thin v J a) (one : Function.Injective v) :
    N.Assumptions (F.Near v J a d) t D m d u := by
  refine ⟨hd,h.pos,h.constant,h.large,h.degree,h.fixed,h.sparse,?_,?_,?_⟩
  · exact fun _ _ _ {_ _} e ↦ F.near_symm v J e
  · intro r hr _ x
    exact thin.count one ha (by omega) (by omega) x
  · intro r _ hru
    have hd := h.constant
    have ht := h.pos
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega))
      (Nat.pow_le_pow_right (by decide) hru)).trans h.room

theorem clean_avoids {R : ℕ → V → V → Prop} {live : W → Bool}
    (h : N.Clean R d u live) : N.Avoid live R d u :=
  fun p hn lo hi used ↦ h.excludes p hn lo hi used

end VTHam.Columns
end
end

section
/-!
# A4. Reading both mixed and signed estimates from the same test

A complement of the binary input reverses the order of its two colours.
This gives a sum and a difference of the same two scores.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation VT73.Sample
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples.Data
open Extension Sampling Scores

variable {V I : Type} [Fintype V] [Fintype I] {Q : I → Type} [∀ i, Fintype (Q i)]
  {m : ℕ} {B k δ ε p : ℝ} {R P : Weight V}
  {S : Data Q m R P B}
  {law : (i : I) → Q i → ℝ} {x : ∀ i, Q i}
  {M : V → V → ℝ} {D C W U : Finset V}
  {σ F y : V → ℝ}

def complement (F : V → ℝ) (v : V) := 1 - F v

lemma complement_binary (bin : Binary F) : Binary (complement F) := by
  intro v
  rcases bin v with e|e <;> simp [complement,e]

lemma same_energy (P : Weight V) (F : V → ℝ) : P.energy (complement F) = P.energy F := by
  unfold Weight.energy Weight.cross Weight.localCost
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  unfold complement
  ring

lemma complement_avg {A : V → V → ℝ} (h : Extension.Local A U R p) (F : V → ℝ) :
    fraction A U (complement F) = complement (fraction A U F) := by
  funext v
  have eq : (∑ a ∈ U, A v a * complement F a) =
      density A U v - ∑ a ∈ U, A v a * F a := by
    simp only [density,complement,mul_sub,mul_one,sum_sub_distrib]
  rw [fraction,eq,sub_div,div_self (h.positive v).ne']
  rfl

lemma same_avg {A : V → V → ℝ} (F : V → ℝ) (U : Finset V) (y : V → ℝ) :
    fraction A U (extend U F y) = fraction A U F := by
  funext v
  rw [fraction,fraction]
  congr 1
  exact sum_congr rfl fun a ha => by simp [Extension.extend,ha]

theorem Pass.both (h : S.Pass law x U δ)
    (l : Extension.Local (screened R S.hue) U R p) (bin : Binary F)
    (eq : y = fraction (screened R S.hue) U F) :
    |∑ v, ∑ w, S.H v w * S.shift law x v w * dis y v w| ≤ 2*δ * P.energy F ∧
    |∑ v, ∑ w, S.H v w * S.shift law x v w * (y v - y w)| ≤ 2*δ * P.energy F := by
  have a := h _ bin
  have b := h _ (complement_binary bin)
  rw [← eq] at a
  rw [complement_avg l,← eq,same_energy] at b
  have pos : (∑ v, ∑ w, S.H v w * S.shift law x v w * dis y v w) =
      S.statistic law x y + S.statistic law x (complement y) := by
    simp only [statistic,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold dis K complement; ring
  have neg : (∑ v, ∑ w, S.H v w * S.shift law x v w * (y v - y w)) =
      S.statistic law x y - S.statistic law x (complement y) := by
    simp only [statistic,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold complement; ring
  rw [pos,neg,two_mul,add_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add a b),(abs_sub _ _).trans (add_le_add a b)⟩

lemma Pass.edge (h : S.Pass law x U δ)
    (l : Extension.Local (screened R S.hue) U R p) (bin : Binary F)
    (eq : y = fraction (screened R S.hue) U F)
    (point : ∀ v w, S.H v w*S.shift law x v w =
      P.w v w*(Scores.hit C W v w - M v w)) :
    |toll P (fun v w => Scores.hit C W v w - M v w) (dis y)| ≤ 2*δ * P.energy F := by
  have le := (h.both l bin eq).1
  simp only [point] at le
  exact le

lemma Pass.signed (h : S.Pass law x U δ)
    (l : Extension.Local (screened R S.hue) U R p) (bin : Binary F)
    (eq : y = fraction (screened R S.hue) U F)
    (point : ∀ v w, S.H v w*S.shift law x v w =
      P.w v w*(Scores.hit C W v w - M v w)*σ v) :
    |toll P (fun v w => Scores.hit C W v w - M v w) (gradient σ y)| ≤ 2*δ * P.energy F := by
  have le := (h.both l bin eq).2
  simp only [point,mul_assoc] at le
  simpa only [toll,gradient,mul_assoc] using le

lemma Pass.anchors {a : V → V} (h : S.Pass law x U δ)
    (l : Extension.Local (screened R S.hue) U R p) (bin : Binary F)
    (eq : y = fraction (screened R S.hue) U F)
    (point : ∀ v w, S.H v w*S.shift law x v w =
      if w = a v then σ v*(sel U v - p*(1 - sel D v)) else 0) :
    |pivotScore σ U D p a y| ≤ 2*δ * P.energy F := by
  have le := (h.both l bin eq).2
  simpa only [point,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,pivotScore] using le

lemma Pass.upper {b c : ℝ}
    (h : S.Pass law x U δ)
    (l : Extension.Local (screened R S.hue) U R p) (bin : Binary F)
    (eq : y = fraction (screened R S.hue) U F)
    (point : ∀ v w, S.H v w*S.shift law x v w =
      P.w v w*(Scores.hit C W v w - M v w))
    (cap : ∀ v w, 0 < P.w v w → M v w ≤ 2*(b*c))
    (room : 2*δ ≤ b*c/1000) :
    Upper P U F y C W b c := by
  let t := extend U F y
  have le := h.edge l (extend_binary (y := y) bin)
    (eq.trans (same_avg F U y).symm) point
  exact Scores.upper (A := P.energy t) (y := y) (by rw [eq]; exact l.unit bin) cap
    (le.trans ((mul_le_mul_of_nonneg_right room (P.energy_nonneg t)).trans_eq (by ring)))

theorem Pass.margins {a : V → V} {T A : Data Q m R P B}
    (h : S.Pass law x U δ) (s : T.Pass law x U δ) (q : A.Pass law x U δ)
    (l : Extension.Local (screened R S.hue) U R p) (bin : Binary F)
    (colT : T.hue = S.hue) (colA : A.hue = S.hue)
    (eq : y = fraction (screened R S.hue) U F)
    (point : ∀ v w, S.H v w*S.shift law x v w =
      P.w v w*(Scores.hit U U v w - M v w))
    (sgn : ∀ v w, T.H v w*T.shift law x v w =
      P.w v w*(Scores.hit U U v w - M v w)*σ v)
    (anchor : ∀ v w, A.H v w*A.shift law x v w =
      if w = a v then σ v*(sel U v - p*(1 - sel D v)) else 0)
    (bias : Bias P M D p) (center : Centered σ U D p a) (bal : ∑ v ∈ D, σ v = 0)
    (cap : p ≤ 1) (room : 2*δ ≤ p^2/16384) :
    Margins P σ U D p a M y (P.energy (extend U F y)) := by
  have f := extend_binary (y := y) (U := U) bin
  have ext := eq.trans (same_avg F U y).symm
  have num := mul_le_mul_of_nonneg_right room (P.energy_nonneg (extend U F y))
  refine ⟨bias,center,bal,(h.edge l f ext point).trans (num.trans_eq (by ring)),
    (s.signed (by rw [colT]; exact l) f (by rw [colT]; exact ext) sgn).trans
      (num.trans_eq (by ring)),?_⟩
  refine (q.anchors (by rw [colA]; exact l) f (by rw [colA]; exact ext) anchor).trans
    (num.trans ?_)
  have sq : p^2 ≤ p := by rw [sq]; exact mul_le_of_le_one_right l.pos.le cap
  linarith only [mul_le_mul_of_nonneg_right sq (P.energy_nonneg (extend U F y))]

end VTHam.Layers.Triples.Data
end
end

section
/-!
# A4. Joint realization of the local and three-step tests

Each test may have a different gate, middle observable and middle walk.
All are functions on one finite product probability space.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Sample VT73.Orientation
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples
open Sampling Extension Data

variable {V I C J : Type} [Fintype V] [Fintype I] [Fintype C] [Fintype J]
  {Q : I → Type} [∀ i, Fintype (Q i)]
  {law : (i : I) → Q i → ℝ}
  {m : ℕ} {B k δ ε p μ b : ℝ} {R P W : Weight V}
  {U D : Finset V} {key : V → I} {color : I → Fin m}

def CleanTests (L : C → Data Q m R P B) (law : (i : I) → Q i → ℝ)
    (k : ℝ) (x : ∀ i, Q i) :=
  ∀ j F, Binary F → |(L j).total law x F| ≤ quarter k * ((9*B+288)*P.energy F)

theorem register (L : C → Data Q m R P B) (fit : ∀ j, (L j).Sized k)
    (r : Ready k) (few : (Fintype.card C:ℝ) ≤ k^2)
    (hp : ∀ i, law i ∈ laws (Q i))
    {a b : (∀ i, Q i) → Prop}
    (h : Guaranteed law (fun _ => slack k) (fun _ => 1/k^599) a)
    (h' : Guaranteed law (fun _ => slack k) (fun _ => 1/k^599) b) :
    ∃ x, a x ∧ b x ∧ CleanTests L law k x := by
  have kp := r.pos
  have all := Guaranteed.family univ (fun _ _ => 1/k^599)
    (fun j x => ∀ F, Binary F →
      |(L j).total law x F| ≤ quarter k * ((9*B+288)*P.energy F))
    (fun j => (fit j).guarantee law hp)
  have room : 1/k^599 + (1/k^599 + (Fintype.card C:ℝ)*(1/k^599)) ≤ slack k := by
    have a : 2+(Fintype.card C:ℝ) ≤ k^279 := by
      have two : 2 ≤ k^2 := (by linarith only [r.big] : 2 ≤ k).trans
        (le_self_pow₀ r.one (by decide))
      refine le_trans ?_ (pow_le_pow_right₀ r.one (show (3:ℕ) ≤ 279 by decide))
      linarith only [two,few,mul_le_mul_of_nonneg_right r.big (sq_nonneg k),sq_nonneg k]
    unfold slack
    field_simp
    <;> linarith only [a]
  obtain ⟨x,_,e,f,g⟩ := chooseGuaranteed (h.combine (h'.combine all)) hp
    (fun _ => r.slack_bound.2) (fun _ => by simpa only [sum_const,card_univ,nsmul_eq_mul] using room)
  exact ⟨x,e,f,fun j => g j (mem_univ j)⟩

def RowsOK (R : Weight V) (U : Finset V) (p ε : ℝ) :=
  ∀ v, |R.mass v U - p| ≤ ε

lemma RowsOK.cap (h : RowsOK R U p ε) (le : ε ≤ p) (v : V) : R.mass v U ≤ 2*p := by
  linarith only [(abs_le.mp (h v)).2,le]

lemma RowsOK.near (h : RowsOK R U p ε) (pp : 0 < p) (le : ε ≤ p/64) (v : V) :
    |1-R.mass v U/p| ≤ 1/64 := by
  rw [abs_sub_comm,div_sub_one pp.ne',abs_div,abs_of_pos pp,div_le_iff₀ pp]
  linarith only [h v,le]

lemma RowsOK.mix (h : RowsOK R U p ε) (mn : 0 ≤ μ) (ms : μ ≤ 1/2) (W : Weight V) :
    RowsOK (Metric.mix R W mn ms) U p (ε+μ) := by
  intro v
  have a : R.mass v U ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => R.nn v x)).trans_eq (R.stochastic v)
  have b : W.mass v U ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => W.nn v x)).trans_eq (W.stochastic v)
  have c : 0 ≤ R.mass v U := sum_nonneg fun x _ => R.nn v x
  have e : 0 ≤ W.mass v U := sum_nonneg fun x _ => W.nn v x
  have eq : (Metric.mix R W mn ms).mass v U = (1-μ)*R.mass v U + μ*W.mass v U := by
    simp only [Weight.mass,Metric.mix,Finset.mul_sum,sum_add_distrib]
  rw [eq,abs_le]
  constructor
  · linarith only [(abs_le.mp (h v)).1,mul_le_mul_of_nonneg_left a mn,mul_nonneg mn e]
  linarith only [(abs_le.mp (h v)).2,mul_le_mul_of_nonneg_left b mn,mul_nonneg mn c]

lemma RowsOK.screen (h : RowsOK R U p ε) (c : Coloring R key color) (v : V) :
    |density (screened R (fun y => color (key y))) U v-p| ≤ ε+2/(m:ℝ) := by
  let f (y) := if color (key y) = color (key v) then R.w v y else 0
  have fn (y) : 0 ≤ f y := by unfold f; split; exact R.nn _ _; exact le_rfl
  have a : (∑ y ∈ U, f y) ≤ 2/(m:ℝ) := by
    have le := c v (color (key v))
    rw [Fintype.card_fin] at le
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun x _ _ => fn x)).trans (le_trans (le_of_eq ?_) le)
    refine sum_congr rfl fun y _ => ?_
    by_cases e : color (key y) = color (key v) <;> simp [f,e]
  have eq : density (screened R (fun y => color (key y))) U v =
      R.mass v U - ∑ y ∈ U, f y := by
    rw [density,Weight.mass,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : color (key y) = color (key v) <;> simp [screened,e,f]
  rw [eq,sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add (h v) ((abs_of_nonneg
    (sum_nonneg fun y _ => fn y)).trans_le a))

lemma RowsOK.supply (h : RowsOK R U p ε) (c : Coloring R key color) (pp : 0 < p)
    (room : ε + 2/(m:ℝ) ≤ p/2) :
    Extension.Local (screened R (fun y => color (key y))) U R p := by
  refine ⟨pp,?_,?_,?_⟩
  · intro v a
    unfold screened
    split; exact R.nn _ _; exact le_rfl
  · intro v a
    unfold screened
    split; exact le_rfl; exact R.nn _ _
  intro v
  linarith only [(abs_le.mp (h.screen c v)).1,room]

structure Window (Q : I → Type) (key : V → I) where
  width : ℝ
  pos : 0 < width
  cap : width ≤ 1
  chosen : (∀ i, Q i) → Finset V
  dep : ∀ v, Reads {key v} (fun x => sel (chosen x) v)

namespace Window

variable (w : Window Q key)

def probe : Sample.Tests Q V where
  use v := {key v}
  obs v x := sel (w.chosen x) v
  binary v x := sel_binary _ _
  reads := w.dep

def Marginal (law : (i : I) → Q i → ℝ) (D : Finset V) :=
  ∀ v, E law (w.probe.obs v) = w.width*(1-sel D v)

lemma total (R : Weight V) (v : V) (x : ∀ i, Q i) :
    w.probe.total (R.w v) x = R.mass v (w.chosen x) := by
  rw [Weight.mass,← sum_sel]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma mean (h : w.Marginal law D) (R : Weight V) (v : V) :
    E law (w.probe.total (R.w v)) = w.width*(1-R.mass v D) := by
  rw [Sample.Tests.total_E,Weight.mass,← sum_sel D,← R.stochastic v]
  rw [← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun a _ => by rw [h]; ring

lemma rows (h : w.Marginal law D)
    (bad : ∀ v, R.mass v D ≤ b) (x : ∀ i, Q i)
    (test : ∀ v, |w.probe.err law (R.w v) x| < δ) :
    RowsOK R (w.chosen x) w.width (δ+b) := by
  intro v
  have t := test v
  rw [Sample.Tests.err,total,w.mean h] at t
  have nn : 0 ≤ R.mass v D := sum_nonneg fun a _ => R.nn v a
  rw [abs_le]
  constructor
  · linarith only [(abs_lt.mp t).1,mul_le_of_le_one_left nn w.cap,bad v]
  linarith only [(abs_lt.mp t).2,mul_nonneg w.pos.le nn,nn,bad v]

end Window

variable {G : SimpleGraph V} {d n : ℕ}

theorem rows (r : VTHam.Layers.Rows.Size k n d) (hp : ∀ i, law i ∈ laws (Q i))
    (reg : Regular G d) (w : Metric.OnGraph G R)
    (bound : ∀ i, (fiber key i).card ≤ n)
    {a : ℝ} (an : 0 ≤ a) (cap : ∀ v z, R.w v z ≤ a)
    (price : (n:ℝ)*a ≤ 1/k^8)
    (L : J → Window Q key) (marg : ∀ j, (L j).Marginal law D)
    (few : (Fintype.card J:ℝ) ≤ k^2) :
    Guaranteed law (fun _ => slack k) (fun _ => 1/k^599)
      (fun x => ∀ j, RowsOK R ((L j).chosen x) (L j).width (1/k^2+(D.card:ℝ)*a)) := by
  have ok := r.family law hp reg w bound (fun j => (L j).probe) (fun _ _ => rfl)
    an cap price few
  refine ok.weaken (fun _ => le_rfl) ?_
  intro x good j
  exact (L j).rows (marg j) (fun v => by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun z _ => cap v z) x (good j)

theorem passes {L : C → Data Q m R P B} (hp : ∀ i, law i ∈ laws (Q i))
    {x : ∀ i, Q i} (clean : CleanTests L law k x)
    (j : C) (z : (L j).Separated δ)
    (gate : (L j).OpenOn x U)
    (rows : RowsOK R U p ε) (pp : 0 < p) (cap : p ≤ 1) (en : 0 ≤ ε)
    (room : ε + 2/(m:ℝ) ≤ p/2) :
    (L j).Pass law x U (driftBound B k δ (ε + 2/(m:ℝ)) p) := by
  exact Data.restore law gate hp z (rows.supply (L j).colors pp room) cap
    (by positivity) (rows.screen (L j).colors) (clean j)

end VTHam.Layers.Triples
end
end

section
/-!
# A6. The augmented matching with explicit multiplicities and cut costs

Free copies have a signed cut certificate, for instance from Paper.charge
or red-blue cancellation. Frozen copies only need a balance condition.
The two classes share the same graph of permitted external edges.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers

namespace VTHam.Layers.Copies
open Sampling Sampling.Choice Extension

variable {V I E K : Type} [Fintype V] [Fintype I] [Fintype E] [Fintype K]
    {G : SimpleGraph V} {R P : Weight V} {d μ τ k p : ℝ}
    {σ : V → ℝ} {U D : Finset V}

def Twice (a : E → V) := ∀ v, (univ.filter fun i => a i = v).card ≤ 2

lemma sum_twice {a : E → V} (two : Twice a) (f : V → ℝ) (nn : ∀ v, 0 ≤ f v)
    (S : Finset V) (sub : ∀ i, a i ∈ S) : ∑ i, f (a i) ≤ 2 * ∑ v ∈ S, f v := by
  have eq := sum_fiberwise_of_maps_to (g := a) (s := univ) (t := S)
    (fun i _ => sub i) (fun i => f (a i))
  rw [← eq,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  calc
    _ = ∑ _ ∈ univ.filter (fun i => a i = v), f v := sum_congr rfl fun i hi => by
      rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast two v) (nn v)

def link (J : SimpleGraph V) (U : Finset V) (a : E → V) (i : E) (w : ↥U) :=
  J.Adj (a i) w

def permit (J : SimpleGraph V) (U : Finset V) (a : E → V) (c : ℝ)
    (i : E) (w : ↥U) := if J.Adj (a i) w then c else 0

lemma licenses {J : SimpleGraph V} {a : E → V} {c : ℝ} (cn : 0 ≤ c)
    (rows : ∀ i, 1 ≤ (∑ w ∈ U, if J.Adj (a i) w then c else 0)) :
    Hall.Licenses (link J U a) (permit J U a c) := by
  refine ⟨?_,?_,?_⟩
  · intro i w
    unfold permit; split; exact cn; exact le_rfl
  · intro i
    have r := rows i
    rw [sum_subtype U (fun _ => Iff.rfl)] at r
    exact r
  intro i w h
  unfold permit at h
  split at h
  · rename_i e; exact e
  exact (lt_irrefl _ h).elim

lemma licenseCost {J : SimpleGraph V} {a : E → V} {c : ℝ}
    (two : Twice a) (cn : 0 ≤ c) (F : V → ℝ) :
    Hall.toll (permit J U a c) (F ∘ a) (Ten.Layers.restrict U F) ≤
      4*c*Paper.price J F := by
  let h (v w : V) := if J.Adj v w then |F v - F w| else 0
  have nn (v w : V) : 0 ≤ h v w := by unfold h; split; exact abs_nonneg _; exact le_rfl
  let f (v) := ∑ w, h v w
  have le := sum_twice two f (fun v => sum_nonneg fun w _ => nn v w)
    univ (fun _ => mem_univ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left le cn).trans_eq ?_)
  · rw [Hall.toll,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun w _ _ => nn (a i) w)) cn)
    rw [Finset.mul_sum,sum_subtype U (fun _ => Iff.rfl)]
    exact sum_le_sum fun w _ => by
      by_cases hit : J.Adj (a i) w <;> simp [permit,h,hit,Ten.Layers.restrict]
  unfold f h Paper.price
  ring

lemma frozenCost {b : E → V} (side : ∀ v, |σ v| = 1) (two : Twice b)
    (sub : ∀ i, b i ∈ D) (bal : ∑ i, σ (b i) = 0) (F : V → ℝ) (r : ℝ) :
    (∑ i, σ (b i)*F (b i)) ≤ 2*∑ v ∈ D, |F v-r| := by
  have eq : (∑ i, σ (b i)*F (b i)) = ∑ i, σ (b i)*(F (b i)-r) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,bal,zero_mul,sub_zero]
  rw [eq]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (sum_twice two (fun v => |F v-r|) (fun _ => abs_nonneg _) D sub)
  exact (le_abs_self _).trans_eq (by rw [abs_mul,side,one_mul])

def Charged (a : I → V) (σ : V → ℝ) (J : K → SimpleGraph V) (m : K → ℕ) :=
  ∀ F : V → ℝ, Binary F → |∑ i, σ (a i)*F (a i)| ≤ ∑ j, (m j:ℝ)*Paper.price (J j) F

lemma Charged.bal {a : I → V} {J : K → SimpleGraph V} {m : K → ℕ}
    (h : Charged a σ J m) : ∑ i, σ (a i) = 0 := by
  have le := h (fun _ => 1) (fun _ => Or.inr rfl)
  simpa [Paper.price] using le

structure Budget (J : K → SimpleGraph V) (m : K → ℕ)
    (A : SimpleGraph V) (c : ℝ) (D : Finset V) (F : V → ℝ) (r e : ℝ) : Prop where
  cost : (∑ j, (m j:ℝ)*Paper.price (J j) F) + 2*(∑ v ∈ D, |F v-r|) +
    4*c*Paper.price A F ≤ e/2

theorem budget {J : K → SimpleGraph V} {m : K → ℕ}
    {A : SimpleGraph V} {F : V → ℝ} {c r e M s t : ℝ} {q : K → ℝ}
    (paid : ∀ j, Paper.price (J j) F ≤ M*q j*(e/p))
    (ice : (∑ v ∈ D, |F v-r|) ≤ s*(e/p))
    (edge : c*Paper.price A F ≤ t*(e/p))
    (pp : 0 < p) (en : 0 ≤ e)
    (room : M*(∑ j, (m j:ℝ)*q j) + 2*s + 4*t ≤ p/2) :
    Budget J m A c D F r e := by
  have sum : (∑ j, (m j:ℝ) * Paper.price (J j) F) ≤
      M*(∑ j, (m j:ℝ)*q j)*(e/p) := by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
      (paid j) (Nat.cast_nonneg (m j))).trans_eq (by ring)
  have le := mul_le_mul_of_nonneg_right room (div_nonneg en pp.le)
  have id : p/2*(e/p) = e/2 := by field_simp
  exact ⟨by linarith only [sum,ice,edge,le,id]⟩

variable {a : I → V} {b : E → V} {J : K → SimpleGraph V} {m : K → ℕ}
    {A : SimpleGraph V} {c : ℝ}

lemma charged (paper : Charged a σ J m) (side : ∀ v, |σ v| = 1)
    (two : Twice b) (twice : Twice (Sum.elim a b))
    (sub : ∀ i, b i ∈ D) (bal : ∑ i, σ (b i) = 0) (cn : 0 ≤ c)
    {F : V → ℝ} (bin : Binary F)
    {r e : ℝ} (pay : Budget J m A c D F r e) :
    (∑ i : I ⊕ E, σ (Sum.elim a b i)*F (Sum.elim a b i)) +
      Hall.toll (permit A U (Sum.elim a b) c)
        (F ∘ Sum.elim a b) (Ten.Layers.restrict U F) ≤ e/2 := by
  rw [Fintype.sum_sum_type]
  exact (add_le_add (add_le_add (abs_le.mp (paper F bin)).2 (frozenCost side two sub bal F r))
    (licenseCost twice cn F)).trans pay.cost

lemma twice_right (twice : Twice (Sum.elim a b)) : Twice b := by
  intro v
  refine le_trans ?_ (twice v)
  exact card_le_card_of_injOn (fun e => Sum.inr e)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    (fun _ _ _ _ h => Sum.inr.inj h)

variable {H : Smoothing G R P d μ} {choice : Choice H τ} {s : Calibrated P σ U p}
  {z : ↥(arcs P U σ) → Bool}

theorem matching (sample : InternalSample choice s k z) (paper : Charged a σ J m)
    (twice : Twice (Sum.elim a b)) (sub : ∀ i, b i ∈ D) (bal : ∑ i, σ (b i) = 0)
    (opp : ∀ v w, A.Adj v w → σ v = -σ w)
    (cn : 0 ≤ c) (rows : ∀ i, 1 ≤ ∑ w ∈ U, if A.Adj (Sum.elim a b i) w then c else 0)
    (cert : ∀ x, Binary x → ∃ y e r, Receiver P U x y p e ∧
      Tested P σ U x y p ∧ Upper P U x y U univ p 1 ∧
      Budget J m A c D (Extension.extend U x y) r e) :
    ∃ M : (Hall.adjoin (localGraph s.sides z) (link A U (Sum.elim a b))).Subgraph,
      M.IsPerfectMatching := by
  let f := Sum.elim a b
  refine Hall.with_copies (σ := Ten.Layers.restrict U σ) (θ := σ ∘ f)
    (fun u => s.sides.sign u) (fun _ _ h => local_side s.sides z h)
    (fun i => s.sides.sign _) (fun i u h => opp (f i) u h) ?_ (licenses cn rows) ?_
  · change (∑ v : ↥U, σ v) + (∑ i, (σ ∘ f) i) = 0
    rw [InternalSample.balance s,Fintype.sum_sum_type]
    change 0 + ((∑ i, σ (a i)) + ∑ i, σ (b i)) = 0
    rw [paper.bal,bal,zero_add,zero_add]
  intro X bin inc
  obtain ⟨y,e,r,rec',test,up,pay⟩ := cert (pad U X) (pad_binary bin)
  have ext : Ten.Layers.restrict U (pad U X) = X := funext fun i => pad_on X i
  have inc' : Hall.Increasing (localGraph s.sides z) (Ten.Layers.restrict U σ)
      (Ten.Layers.restrict U (pad U X)) := by rw [ext]; exact inc
  have inner := choice.internalGap s.sides rec' s.near test up
    sample.rate sample.pos sample.small z sample.controls inc'
  rw [Extension.signed,sum_subtype U (fun _ => Iff.rfl)] at inner
  have i : (∑ v : ↥U, Ten.Layers.restrict U σ v * X v) ≤ -e/2 := by
    simpa only [pad_on,Ten.Layers.restrict] using inner
  let F := Extension.extend U (pad U X) y
  refine ⟨F ∘ f,?_⟩
  have eq : Ten.Layers.restrict U F = X := by
    funext v
    change F v = X v
    simp [F,Extension.extend,v.property,pad_on]
  have le := charged (U := U) paper s.sides.abs (twice_right twice) twice
    sub bal cn (extend_binary rec'.bin) pay
  rw [eq] at le
  change (∑ v : ↥U, Ten.Layers.restrict U σ v * X v) +
    (∑ j, σ (f j)*F (f j)) + Hall.toll (permit A U f c) (F ∘ f) X ≤ 0
  rw [add_assoc]
  exact (add_le_add i le).trans (by linarith)

end VTHam.Layers.Copies
end
end

section
/-!
# A4. The actual edge, signed and anchor observables

Locations have a common input key and each registered window has a
one-input membership test. The full set is included as either endpoint
of a pair query without drawing another permutation.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Sample VT73.Orientation
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples
open Scores

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
  {Q : I → Type} [∀ i, Fintype (Q i)]
  {m : ℕ} {B k d p μ : ℝ} {R P : Weight V}
  {U D : Finset V} {G : SimpleGraph V} {key : V → I} {color : I → Fin m}
  {a : V → V} {σ : V → ℝ}

structure Site (G : SimpleGraph V) (R P : Weight V) (d μ B : ℝ)
    (key : V → I) (a : V → V) (σ : V → ℝ) : Prop where
  smooth : Smoothing G R P d μ
  large : 1 ≤ d
  sides : Sides P σ
  two : 2 ≤ B
  size : ∀ i, ((fiber key i).card:ℝ) ≤ B
  follows : ∀ v, key (a v) = key v
  col : ∀ w, (∑ v, if w = a v then (1:ℝ) else 0) ≤ B
  near : ∀ v, ∃ q : G.Walk v (a v), (q.length:ℝ) ≤ B
  loss : ∀ F, Binary F → ∑ v, gap F v (a v) ≤ B * P.energy F

lemma Window.mem (l : Window Q key) (v : V) (s t : ∀ i, Q i)
    (same : s (key v) = t (key v)) :
    v ∈ l.chosen s ↔ v ∈ l.chosen t := by
  have h := l.dep v s t (fun i hi => by rw [mem_singleton.mp hi]; exact same)
  by_cases e : v ∈ l.chosen s <;> by_cases q : v ∈ l.chosen t <;>
    simp_all only [sel,e,q,ite_true,ite_false,not_true_eq_false,not_false_eq_true] <;> norm_num at *

def allWindow (Q : I → Type) (key : V → I) : Window Q key where
  width := 1
  pos := zero_lt_one
  cap := le_rfl
  chosen _ := univ
  dep _ _ _ _ := rfl

def plus (L : J → Window Q key) : Option J → Window Q key
  | some j => L j
  | none => allWindow Q key

abbrev Query (J : Type) := (Option J × Option J) ⊕ Bool

def unitObs (L : J → Window Q key) (s : ∀ i, Q i) (j : Option J) (v : V) :=
  sel ((plus L j).chosen s) v

def observable (L : J → Window Q key) (σ : V → ℝ) (j : J) :
    Query J → V → V → (∀ i, Q i) → ℝ
  | .inl (b,c), v,w,s => unitObs L s b v * unitObs L s c w
  | .inr false, v,w,s => σ v * (unitObs L s (some j) v * unitObs L s (some j) w)
  | .inr true, v,_,s => σ v * unitObs L s (some j) v

def central (P : Weight V) (a : V → V) : Query J → V → V → ℝ
  | .inl _, v,w => P.w v w
  | .inr false, v,w => P.w v w
  | .inr true, v,w => if w = a v then 1 else 0

namespace Site

variable (u : Site G R P d μ B key a σ)
    (c : Coloring R key color) (L : J → Window Q key) (j : J) (q : Query J)

lemma mark_size (s : Sides P σ) (v w : V) (x : ∀ i, Q i) :
    |observable L σ j q v w x| ≤ 1 := by
  have le (t b) : |unitObs L x t b| ≤ 1 :=
    (abs_of_nonneg (sel_nn _ _)).trans_le (sel_le _ _)
  rcases q with ⟨b,e⟩|(_|_)
  · rw [observable,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (le e w)).trans (le b v)
  · rw [observable,abs_mul,s.abs,one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (le _ _)).trans (le _ _)
  rw [observable,abs_mul,s.abs,one_mul]
  exact le _ _

lemma mark_local (σ : V → ℝ) (v w : V) :
    Reads {key v,key w} (observable L σ j q v w) := by
  intro x y same
  have left (t : Option J) : unitObs L x t v = unitObs L y t v :=
    (plus L t).dep v x y (fun i hi => same i (by rw [mem_singleton.mp hi]; simp))
  have right (t : Option J) : unitObs L x t w = unitObs L y t w :=
    (plus L t).dep w x y (fun i hi => same i (mem_insert_of_mem hi))
  rcases q with ⟨b,e⟩|(_|_) <;> simp only [observable,left,right]

theorem site_bounds (u : Site G R P d μ B key a σ) :
    (∀ v w, 0 ≤ central P a q v w) ∧
    (∀ v, ∑ w, central P a q v w ≤ B) ∧
    (∀ w, ∑ v, central P a q v w ≤ B) ∧
    ∀ F, Binary F → ∑ v, ∑ w, central P a q v w * gap F v w ≤ B*P.energy F := by
  have edge : (∀ v w, 0 ≤ P.w v w) ∧
      (∀ v, ∑ w, P.w v w ≤ B) ∧ (∀ w, ∑ v, P.w v w ≤ B) ∧
      ∀ F, Binary F → ∑ v, ∑ w, P.w v w * gap F v w ≤ B*P.energy F := by
    have one : 1 ≤ B := by linarith only [u.two]
    refine ⟨P.nn,fun v => (P.stochastic v).trans_le one,?_,?_⟩
    · intro w
      simp_rw [fun v => P.symm v w]
      exact (P.stochastic w).trans_le one
    intro F bin
    exact (Extension.global P bin).trans_le (mul_le_mul_of_nonneg_right u.two (P.energy_nonneg _))
  rcases q with h|(_|_)
  · exact edge
  · exact edge
  refine ⟨?_,?_,u.col,?_⟩
  · intro v w
    rw [central]; split <;> norm_num
  · intro v
    simp only [central,sum_ite_eq',mem_univ,ite_true]
    linarith only [u.two]
  intro F bin
  simpa only [central,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true] using u.loss F bin

def scene (u : Site G R P d μ B key a σ) (c : Coloring R key color) :
    Data Q m R P B where
  H := central P a q
  one := by linarith only [u.two]
  nn := (u.site_bounds q).1
  row := (u.site_bounds q).2.1
  col := (u.site_bounds q).2.2.1
  cost := (u.site_bounds q).2.2.2
  compare := u.smooth.dominates
  key := key
  size := u.size
  color := color
  colors := c
  obs := observable L σ j q
  range := mark_size L j q u.sides
  local_obs := mark_local L j q σ
  take v w x := v ∈ (L j).chosen x ∧ w ∈ (L j).chosen x
  local_take := by
    intro v w x y same
    exact and_congr ((L j).mem v x y (same _ (by simp)))
      ((L j).mem w x y (same _ (by simp)))

def list (u : Site G R P d μ B key a σ) (c : Coloring R key color)
    (L : J → Window Q key) (r : J × Query J) :=
  scene L r.1 r.2 u c

include u c

lemma placed : (scene L j q u c).Placed G d := by
  have dp := u.smooth.uniform.pos
  have one : 1 ≤ B := by linarith only [u.two]
  have edge : (∀ v w, P.w v w ≤ 1) ∧
      (∀ v w, 0 < P.w v w → 1/(2*d) ≤ P.w v w) ∧
      ∀ v w, 0 < P.w v w → ∃ r : G.Walk v w, (r.length:ℝ) ≤ B := by
    have adj (v w) (h : 0 < P.w v w) : G.Adj v w :=
      of_not_not fun no => h.ne' (u.smooth.support _ _ no)
    refine ⟨fun v w => (single_le_sum (f := P.w v) (fun i _ => P.nn v i)
      (mem_univ w)).trans_eq (P.stochastic v),?_,?_⟩
    · intro v w h
      have lower := u.smooth.lower v w
      rw [u.smooth.uniform.edge _ _ (adj _ _ h)] at lower
      exact le_trans (le_of_eq (by ring)) lower
    intro v w h
    exact ⟨.cons (adj _ _ h) .nil,by simpa using one⟩
  rcases q with t|(_|_)
  · exact ⟨edge.1,edge.2.1,edge.2.2⟩
  · exact ⟨edge.1,edge.2.1,edge.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro v w
    change (if w = a v then (1:ℝ) else 0) ≤ 1
    split <;> norm_num
  · intro v w h
    exact le_trans (show 1/(2*d) ≤ 1 by
      rw [div_le_iff₀ (by positivity)]
      linarith only [u.large])
      (by
        change 0 < (if w = a v then (1:ℝ) else 0) at h
        change 1 ≤ (if w = a v then (1:ℝ) else 0)
        split_ifs at * <;> norm_num at *)
  · intro v w h
    change 0 < (if w = a v then (1:ℝ) else 0) at h
    split at h
    · subst w
      exact u.near _
    exact (lt_irrefl _ h).elim

lemma separated (W : Weight V) (mn : 0 ≤ μ) (ms : μ ≤ 1/2)
    (mix : P = Metric.mix R W mn ms) :
    (scene L j q u c).Separated (2/(m:ℝ)+μ) := by
  refine (scene L j q u c).sparse W mn ms ?_ mix
  intro v w n
  rw [← mix]
  change color (key v) ≠ color (key w) at n
  change central P a q v w ≤ _
  rcases q with h|(_|_)
  · exact le_rfl
  · exact le_rfl
  have ne : w ≠ a v := fun e => n (by rw [e,u.follows])
  rw [central,if_neg ne]
  exact P.nn _ _

variable {law : (i : I) → Q i → ℝ} {x : ∀ i, Q i}
def mean (law : (i : I) → Q i → ℝ) (L : J → Window Q key)
    (b f : Option J) (v w : V) :=
  E law (fun x => unitObs L x b v * unitObs L x f w)

lemma shift_edge (b e : Option J) (v w : V) :
    (scene L j (.inl (b,e)) u c).H v w * (scene L j (.inl (b,e)) u c).shift law x v w =
      P.w v w * (Scores.hit ((plus L b).chosen x) ((plus L e).chosen x) v w -
        mean law L b e v w) := by rfl

lemma shift_signed (v w : V) :
    (scene L j (.inr false) u c).H v w * (scene L j (.inr false) u c).shift law x v w =
      P.w v w * (Scores.hit ((L j).chosen x) ((L j).chosen x) v w -
        mean law L (some j) (some j) v w)*σ v := by
  let t (x : ∀ i, Q i) := unitObs L x (some j) v * unitObs L x (some j) w
  change P.w v w * (σ v*t x - E law (fun y => σ v*t y)) =
    P.w v w * (t x - E law t) * σ v
  rw [E_mul]
  ring

lemma shift_anchor (marg : (L j).Marginal law D) (v w : V) :
    (scene L j (.inr true) u c).H v w * (scene L j (.inr true) u c).shift law x v w =
      if w = a v then σ v * (sel ((L j).chosen x) v - (L j).width*(1-sel D v)) else 0 := by
  change (if w = a v then (1:ℝ) else 0) *
    (σ v*(L j).probe.obs v x - E law (fun y => σ v*(L j).probe.obs v y)) = _
  rw [E_mul,marg]
  by_cases e : w = a v
  · simp only [e,ite_true,one_mul,Window.probe,mul_sub]
  simp [e]

end Site
end VTHam.Layers.Triples
end
end

section
/-! # Sending the two types of cut certificates to the actual layer theorem -/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph
open VTHam.Layers VTHam.Layers.Sampling VTHam.Layers.Extension
open VT73 VT73.Orientation VT73.Ten.Layers
open scoped Classical

variable {V K I E : Type} [Fintype V] [Fintype K] [Fintype I] [Fintype E]
    {G : SimpleGraph V} {U D : Finset V} {O : Set V} {σ : V → ℝ}
    {J : K → SimpleGraph V} {m : K → ℕ} {d : V → ℤ}

omit [Fintype V] in
lemma twice_of_bound (a : E → V) (h : ∀ v, copies a v ≤ 2) : Copies.Twice a := by
  intro v
  have he : univ.filter (fun i => a i = v) = ({i | a i = v} : Set E).toFinset := by
    ext
    simp
  have hh := h v
  rw [copies_card,Set.ncard_eq_toFinset_card'] at hh
  rw [he]
  omega

lemma Paid.charged (h : Paid (signed σ d) J m)
    (hs : ∀ v, σ v = 1 ∨ σ v = -1) (a : I → V) (hc : copies a = d) :
    Copies.Charged a σ J m := fun F _ => h.on_copies hs a hc F

/-- All receiver data are independent of the later split of the tips.
O is the region where copies are allowed and D contains the frozen points.
These are exactly the analytical hypotheses used by Copies.matching. -/
structure ReceiverData (G : SimpleGraph V) (σ : V → ℝ) (U D : Finset V)
    (O : Set V) (J : K → SimpleGraph V) (m : K → ℕ) where
  R : Weight V
  P : Weight V
  deg : ℝ
  μ : ℝ
  τ : ℝ
  p : ℝ
  k : ℝ
  A : SimpleGraph V
  c : ℝ
  smooth : Smoothing G R P deg μ
  choice : Sampling.Choice smooth τ
  layer : Calibrated P σ U p
  z : ↥(arcs P U σ) → Bool
  sample : InternalSample choice layer k z
  legal : A ≤ G
  opp : ∀ v w, A.Adj v w → σ v = -σ w
  nonneg : 0 ≤ c
  apart : Disjoint (↑U : Set V) O
  rows : ∀ v ∈ O, 1 ≤ ∑ w ∈ U, if A.Adj v w then c else 0
  cert : ∀ x, Binary x → ∃ y e r, Receiver P U x y p e ∧
    Tested P σ U x y p ∧ Upper P U x y U univ p 1 ∧
    Copies.Budget J m A c D (Extension.extend U x y) r e

theorem ReceiverData.serve (r : ReceiverData G σ U D O J m) (a : I → V) (b : E → V)
    (pay : Paid (signed σ d) J m) (count : copies a = d)
    (two : ∀ v, copies (Sum.elim a b) v ≤ 2) (sub : ∀ i, b i ∈ D)
    (bal : ∑ i, σ (b i) = 0) (allowed : ∀ i, Sum.elim a b i ∈ O) :
    ∃ F, Realized G (↑U : Set V) (copies (Sum.elim a b)) F := by
  have h := Copies.matching (b := b) r.sample (pay.charged r.layer.sides.sign a count)
    (twice_of_bound _ two) sub bal r.opp r.nonneg (fun i => r.rows _ (allowed i)) r.cert
  refine realize (U := (↑U : Set V)) (a := Sum.elim a b)
    (fun i => Set.disjoint_right.mp r.apart (allowed i)) ?_ ?_ h
  · exact fun _ _ e => Sampling.Choice.graph_le r.smooth r.layer.sides r.z e
  · exact fun _ _ e => r.legal e

/-- The insertion version has no frozen copies. -/
theorem ReceiverData.serve_free (r : ReceiverData G σ U D O J m) (a : I → V)
    (pay : Paid (signed σ d) J m) (count : copies a = d)
    (two : ∀ v, d v ≤ 2) (allowed : ∀ i, a i ∈ O) :
    ∃ F, Realized G (↑U : Set V) (copies a) F := by
  let b : Empty → V := Empty.elim
  have heq : copies (Sum.elim a b) = copies a := by
    rw [copies_sum]
    funext v
    simp [copies]
  have h := r.serve a b pay count (by rw [heq,count]; exact two)
    (fun i => i.elim) (by simp)
    (by rintro (i|i); exact allowed i; exact i.elim)
  rwa [heq] at h

end VTHam.Join.Cancel
end
end

section
/-!
# A6. Sampling any symmetric restriction of the walk

Each restriction is specified by a simple graph M and a set S. Ordinary,
cross and packing supports use the same cut estimate. The mask only
specifies eligibility. It need not be a subgraph of the ambient graph.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Layers.Sampling
open Extension

variable {V : Type} [Fintype V] {G M T : SimpleGraph V}
  {R P : Weight V} {d μ τ k b : ℝ} {σ : V → ℝ} {S : Finset V}
  {H : Smoothing G R P d μ}

def Mask (P : Weight V) (M : SimpleGraph V) (S : Finset V) (u v : V) :=
  if u ∈ S ∧ v ∈ S ∧ M.Adj u v then P.w u v else 0

def mass (P : Weight V) (M : SimpleGraph V) (S : Finset V) (x : V) :=
  ∑ y, Mask P M S x y

def cost (P : Weight V) (M : SimpleGraph V) (S : Finset V) (b : ℝ) (F : V → ℝ) :=
  (∑ v, ∑ w, Mask P M S v w * gap F v w)/(2*b)

def charge (R P : Weight V) (S : Finset V) (τ : ℝ) (F : V → ℝ) :=
  32*(τ*P.energy F + ∑ v ∈ S, (F v-R.avg F v)^2)

def restricted (P : Weight V) (M : SimpleGraph V) (S : Finset V) (σ : V → ℝ) (b : ℝ)
    (i : ↥(arcs P S σ)) :=
  if M.Adj i.val.1 i.val.2 then P.w i.val.1 i.val.2 / b else 0

lemma mask_symm (P : Weight V) (M : SimpleGraph V) (S : Finset V) (u v : V) :
    Mask P M S u v = Mask P M S v u := by
  simp only [Mask,M.adj_comm v u,P.symm v u,and_left_comm]

lemma cost_point (P : Weight V) (M : SimpleGraph V) (S : Finset V)
    (b : ℝ) (x : V) : cost P M S b (sel {x}) = mass P M S x / b := by
  have diag (u : V) : Mask P M S u u = 0 := by simp [Mask]
  rw [cost,point_sum _ (mask_symm P M S) diag,mass]
  ring

lemma cost_inside (P : Weight V) (M : SimpleGraph V) (S : Finset V)
    (b : ℝ) (F : V → ℝ) :
    cost P M S b F = (∑ v ∈ S, ∑ w ∈ S,
      P.w v w * (if M.Adj v w then gap F v w else 0))/(2*b) := by
  rw [cost]
  congr 1
  rw [← sum_sel S]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_sel S,Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases p : v ∈ S <;> by_cases q : w ∈ S <;> by_cases r : M.Adj v w <;>
    simp [p,q,r,Mask,sel]

lemma full_cost (P : Weight V) (S : Finset V) (b : ℝ) (F : V → ℝ) :
    cost P ⊤ S b F = variation P S S F / (2*b) := by
  rw [cost_inside,variation,integral]
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases h : v = w <;> simp [h,gap]

theorem frame_cost (a : Choice H τ) (s : Sides P σ)
    (M : SimpleGraph V) (S : Finset V) (b : ℝ) {F : V → ℝ} (bin : Binary F) :
    (a.frame S σ).edges.energy (restricted P M S σ b) F = cost P M S b F := by
  let t (v w : V) := if M.Adj v w then gap F v w else 0
  have symm (v w) : t v w = t w v := by simp only [t,M.adj_comm v w,gap_swap F v w]
  rw [cost_inside]
  change _ = (∑ v ∈ S, ∑ w ∈ S, P.w v w * t v w)/(2*b)
  rw [← twice_arcs s S t symm]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  change restricted P M S σ b i * (F i.val.1 - F i.val.2)^2 =
    P.w i.val.1 i.val.2 * t i.val.1 i.val.2 / b
  by_cases hi : M.Adj i.val.1 i.val.2 <;>
    simp [hi,t,restricted,binary_sq bin,div_mul_eq_mul_div]

structure Support (G : SimpleGraph V) (R P : Weight V) (M : SimpleGraph V)
    (S : Finset V) (τ b k : ℝ) (T : SimpleGraph V) : Prop where
  ambient : T ≤ G
  allowed : T ≤ M
  inside : ∀ v w, T.Adj v w → v ∈ S
  positive : 0 < k
  cut : ∀ F, Binary F →
    |Paper.price T F / k - cost P M S b F| ≤ quarter k * (cost P M S b F + charge R P S τ F)

lemma graph_ends (s : Sides P σ) (z : ↥(arcs P S σ) → Bool)
    (v w : V) (h : (graph z s).Adj v w) :
    (∃ i : ↥(arcs P S σ), i.val = (v,w) ∧ kept z i = 1) ∨
      ∃ i : ↥(arcs P S σ), i.val = (w,v) ∧ kept z i = 1 := by
  change entry z v w = 1 at h
  by_cases adj : (v,w) ∈ arcs P S σ
  · left
    exact ⟨⟨_,adj⟩,rfl,by simpa [entry,oriented,adj,reverse_absent s adj] using h⟩
  by_cases rev : (w,v) ∈ arcs P S σ
  · right
    exact ⟨⟨_,rev⟩,rfl,by simpa [entry,oriented,adj,rev] using h⟩
  simp [entry,oriented,adj,rev] at h

lemma graph_inside (s : Sides P σ) (z : ↥(arcs P S σ) → Bool)
    (v w : V) (h : (graph z s).Adj v w) : v ∈ S := by
  rcases graph_ends s z v w h with ⟨i,e,_⟩|⟨i,e,_⟩
  · simpa only [e] using (arc_data i).1.1
  simpa only [e] using (arc_data i).1.2

lemma sampled_price (a : Choice H τ) (s : Sides P σ) (kp : 0 < k)
    (z : ↥(arcs P S σ) → Bool) {F : V → ℝ} (bin : Binary F) :
    Paper.price (graph z s) F / k = (a.frame S σ).edges.energy (normalized k z) F := by
  change edgeCost (graph z s) F / 2 / k = _
  rw [a.cost_eq s z kp bin]
  field_simp

theorem support (a : Choice H τ) (s : Sides P σ) (kp : 0 < k)
    (z : ↥(arcs P S σ) → Bool)
    (allow : graph z s ≤ M)
    (ok : (a.frame S σ).Controls (restricted P M S σ b) (normalized k z) (quarter k)) :
    Support G R P M S τ b k (graph z s) := by
  refine ⟨Choice.graph_le H s z,allow,graph_inside s z,kp,?_⟩
  intro F bin
  rw [sampled_price a s kp z bin,← frame_cost a s M S b bin]
  exact (Frame.cost ok bin).trans (mul_le_mul_of_nonneg_left (a.allowance _ F)
    (quarter_pos kp).le)

theorem sample_restricted (a : Choice H τ) (s : Sides P σ)
    (ready : ∀ t : ℝ, k ≤ t → Ready t) (bp : 0 < b)
    (cap : (1/d+μ)/b ≤ 1/k) (M : SimpleGraph V) (S : Finset V) :
    ∃ T, Support G R P M S τ b k T := by
  have kp := (ready k le_rfl).pos
  have nn (i) : 0 ≤ restricted P M S σ b i := by
    unfold restricted
    split
    · exact div_nonneg (P.nn _ _) bp.le
    exact le_rfl
  have le (i) : restricted P M S σ b i ≤ 1/k := by
    unfold restricted
    split
    · exact (div_le_div_of_nonneg_right (H.cap _ _) bp.le).trans cap
    positivity
  obtain ⟨z,zero,ok⟩ := (a.frame S σ).sample_all ready _ nn le
  refine ⟨graph z s,support a s kp z ?_ ok⟩
  have keptAdj (i) (hi : kept z i = 1) : M.Adj i.val.1 i.val.2 := by
    by_contra n
    have h := zero i (by simp [restricted,n])
    rw [hi] at h
    norm_num at h
  intro v w h
  rcases graph_ends s z v w h with ⟨i,e,hi⟩|⟨i,e,hi⟩
  · simpa only [e] using keptAdj i hi
  simpa only [e] using (keptAdj i hi).symm

theorem InternalSample.support {a : Choice H τ} {s : Calibrated P σ S b}
    {z : ↥(arcs P S σ) → Bool} (h : InternalSample a s k z) :
    Support G R P ⊤ S τ b k (graph z s.sides) := by
  have eq : restricted P ⊤ S σ b = Choice.base P S σ b := by
    funext i
    have ne : i.val.1 ≠ i.val.2 := by
      intro e
      have bad := s.sides.opposite _ _ (arc_pos i)
      have one := (arc_data i).2.1
      rw [← e,one] at bad
      norm_num at bad
    simp [restricted,ne,Choice.base,raw]
  exact Sampling.support a s.sides h.pos z le_top (by rw [eq]; exact h.controls)

namespace Support
variable (t : Support G R P M S τ b k T)
include t

lemma degree (H : Smoothing G R P d μ) (small : τ ≤ 1) (x : V) :
    |((T.neighborSet x).ncard:ℝ)/k - mass P M S x / b| ≤
      quarter k * (mass P M S x / b + 160) := by
  have h := t.cut _ (sel_binary {x})
  have eq : Paper.price T (sel {x}) = ((T.neighborSet x).ncard:ℝ) := by
    change edgeCost T (sel {x}) / 2 = _
    rw [point_cost]
    ring
  rw [eq,cost_point] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (quarter_pos t.positive).le)
  have total : (∑ y ∈ S, (sel {x} y - R.avg (sel {x}) y)^2) ≤ 2*R.energy (sel {x}) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (R.avg_error_sq _)
  have one := energy_point H.support x
  unfold charge
  rw [one]
  linarith only [total,H.dominates (sel {x}),one,small]

lemma max_degree (H : Smoothing G R P d μ) (small : τ ≤ 1)
    (tiny : quarter k * 162 ≤ 1/100) {x : V} (row : mass P M S x / b ≤ 199/100) :
    ((T.neighborSet x).ncard:ℝ) ≤ 2*k := by
  rw [← div_le_iff₀ t.positive]
  have h := mul_le_mul_of_nonneg_left row (quarter_pos t.positive).le
  linarith only [h,(abs_le.mp (t.degree H small x)).2,row,tiny,quarter_pos t.positive]

lemma min_degree (H : Smoothing G R P d μ) (small : τ ≤ 1)
    (tiny : quarter k * 162 ≤ 1/100) {x : V}
    (row : mass P M S x / b ≤ 199/100) (low : 99/100 ≤ mass P M S x / b) :
    98/100*k ≤ ((T.neighborSet x).ncard:ℝ) := by
  rw [← le_div_iff₀ t.positive]
  have h := mul_le_mul_of_nonneg_left row (quarter_pos t.positive).le
  linarith only [h,(abs_le.mp (t.degree H small x)).1,low,tiny,quarter_pos t.positive]

end Support
end VTHam.Layers.Sampling
end
end

section
/-! # Reference matchings and their disjoint unions -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {U : Set V}

/-- Forget the subtype of a layer, leaving all outside vertices isolated. -/
theorem reference {H : SimpleGraph U}
    (edges : ∀ ⦃x y⦄, H.Adj x y → G.Adj x.val y.val)
    (ok : ∃ M : H.Subgraph, M.IsPerfectMatching) :
    ∃ F, F ≤ G ∧ valency F = mass U := by
  obtain ⟨M,perfect⟩ := ok
  let F : SimpleGraph V :=
    { Adj := fun x y => ∃ hx : x ∈ U, ∃ hy : y ∈ U, M.Adj ⟨x,hx⟩ ⟨y,hy⟩
      symm := ⟨fun _ _ ⟨hx,hy,h⟩ => ⟨hy,hx,h.symm⟩⟩
      loopless := ⟨fun _ ⟨_,_,h⟩ => (edges (M.adj_sub h)).ne rfl⟩ }
  refine ⟨F, fun _ _ ⟨_,_,h⟩ => edges (M.adj_sub h), ?_⟩
  funext v
  by_cases hv : v ∈ U
  · obtain ⟨w,hw,unique⟩ := Subgraph.isPerfectMatching_iff.mp perfect ⟨v,hv⟩
    have eq : F.neighborSet v = {w.val} := by
      ext y
      rw [mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_,hy,h⟩
        exact congrArg Subtype.val (unique ⟨y,hy⟩ h)
      · rintro rfl
        exact ⟨hv,w.property,hw⟩
    simp [valency,mass,hv,eq]
  · have eq : F.neighborSet v = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h,_,_⟩ => hv h
    simp [valency,mass,hv,eq]

lemma of_valency {v w : V} (h : valency G = mass U) (e : G.Adj v w) : v ∈ U := by
  have hh := valency_pos e
  rw [h,mass] at hh
  split at hh
  next he => exact he
  next => omega

lemma references_combine (R : I → SimpleGraph V) (Z : I → Set V)
    (sep : Pairwise fun i j => Disjoint (Z i) (Z j))
    (deg : ∀ i, valency (R i) = mass (Z i)) :
    valency (⨆ i, R i) = mass (⋃ i, Z i) := by
  funext v
  by_cases hv : v ∈ ⋃ i, Z i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
    have eq : (⨆ i, R i).neighborSet v = (R i).neighborSet v := by
      ext w
      constructor
      · intro h
        obtain ⟨j,hj⟩ := iSup_adj.mp h
        by_cases he : i = j
        · subst j
          exact hj
        exact (Set.disjoint_left.mp (sep he) hi (of_valency (deg j) hj)).elim
      · exact fun e => iSup_adj.mpr ⟨i,e⟩
    have heq : valency (⨆ i, R i) v = valency (R i) v := by rw [valency,eq]; rfl
    rw [heq,deg,mass,mass,ite_eq_left hi,ite_eq_left hv]
  · have hn : (⨆ i, R i).neighborSet v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨i,hi⟩ := iSup_adj.mp hw
      exact hv (Set.mem_iUnion.mpr ⟨i,of_valency (deg i) hi⟩)
    rw [valency,hn,Set.ncard_empty,mass,ite_eq_right hv]
    rfl

theorem reference_union (Z : I → Set V)
    (sep : Pairwise fun i j => Disjoint (Z i) (Z j))
    (one : ∀ i, ∃ F, F ≤ G ∧ valency F = mass (Z i)) :
    ∃ F, F ≤ G ∧ valency F = mass (⋃ i, Z i) := by
  choose R hr hd using one
  exact ⟨_,iSup_le hr,references_combine R Z sep hd⟩

end VTHam.Join.Cancel
end
end

section
/-!
# A4. Reading the registered layers from one common draw

The conclusion supplies the same extension for all subsequent requests on
a receiving layer. The whole ambient set may be used in either slot of
the estimate for a pair of registered layers.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Sample VT73.Orientation
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples
open Scores Extension Sampling

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
  {Q : I → Type} [∀ i, Fintype (Q i)]
  {m d : ℕ} {B k ε p μ : ℝ} {R P W : Weight V}
  {U D : Finset V} {G : SimpleGraph V} {key : V → I} {color : I → Fin m}
  {a : V → V} {σ : V → ℝ} {law : (i : I) → Q i → ℝ}
  {L : J → Window Q key} {x : ∀ i, Q i}

structure Allocation (L : J → Window Q key) (law : (i : I) → Q i → ℝ)
    (P : Weight V) (σ : V → ℝ) (D : Finset V) (a : V → V) : Prop where
  legal : ∀ i, law i ∈ laws (Q i)
  marginal : ∀ j, (L j).Marginal law D
  frozen : ∑ v ∈ D, σ v = 0
  center : ∀ x j, Centered σ ((L j).chosen x) D (L j).width a
  bias : ∀ j, Bias P (Site.mean law L (some j) (some j)) D (L j).width
  high : ∀ b c v w, 0 < P.w v w → Site.mean law L b c v w ≤
    2*((plus L b).width * (plus L c).width)

def loss (B k μ ε p : ℝ) (m : ℕ) :=
  Data.driftBound B k (2/(m:ℝ)+μ) (ε+2/(m:ℝ)) p

structure Room (D : Finset V) (L : J → Window Q key) (B k μ ε : ℝ)
    (m d : ℕ) : Prop where
  nn : 0 ≤ ε
  enough : ∀ j, ε + 2/(m:ℝ) ≤ (L j).width/2
  point : ∀ j, ε+μ ≤ (L j).width/64
  ice : ∀ j, (D.card:ℝ)*(200000/(μ*d*(L j).width)) ≤ 1/65536
  test : ∀ j, 2*loss B k μ ε (L j).width m ≤ (L j).width^2/16384
  pairs : ∀ j b c, 2*loss B k μ ε (L j).width m ≤
    (plus L b).width * (plus L c).width/1000

structure Readout (R P : Weight V) (σ : V → ℝ) (U : Finset V) (p : ℝ)
    (A : V → V → ℝ) (L : J → Window Q key) (x : ∀ i, Q i) : Prop where
  sides : Sides P σ
  localAvg : Extension.Local A U R p
  balanced : ∑ v ∈ U, σ v = 0
  near : ∀ v ∈ U, |1-P.mass v U/p| ≤ 1/64
  inspect : ∀ F, Binary F → ∃ y e, y = fraction A U F ∧ Receiver P U F y p e ∧
    Tested P σ U F y p ∧ ∀ b c, Upper P U F y
      ((plus L b).chosen x) ((plus L c).chosen x) (plus L b).width (plus L c).width

lemma Readout.calibrated {A : V → V → ℝ} (j : J)
    (h : Readout R P σ ((L j).chosen x) (L j).width A L x) :
    Calibrated P σ ((L j).chosen x) (L j).width := by
  refine ⟨h.sides,h.localAvg.pos,h.balanced,h.near,?_⟩
  intro F bin
  obtain ⟨y,e,_,rec',test,up⟩ := h.inspect F bin
  exact ⟨y,e,rec',test,up (some j) none⟩

lemma balanced (s : Sides P σ) (h : Allocation L law P σ D a)
    (x : ∀ i, Q i) (j : J) : ∑ v ∈ (L j).chosen x, σ v = 0 := by
  have le := h.center x j (fun _ => 1)
  have eq : (∑ v, σ v*(sel ((L j).chosen x) v - (L j).width*(1-sel D v))*1) =
      (∑ v ∈ (L j).chosen x, σ v) -
        (L j).width*((∑ v, σ v) - ∑ v ∈ D, σ v) := by
    rw [← sum_sel ((L j).chosen x),← sum_sel D]
    simp only [Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [s.zero,h.frozen,sub_zero,mul_zero,sub_zero] at eq
  exact eq.symm.trans le

theorem readout (u : Site G R P (d:ℝ) μ B key a σ)
    (conn : G.Connected) (reg : Regular G d)
    (c : Coloring R key color) (alloc : Allocation L law P σ D a)
    (mix : P = Metric.mix R W u.smooth.pos.le u.smooth.small)
    (room : Room D L B k μ ε m d)
    (rows : ∀ j, RowsOK R ((L j).chosen x) (L j).width ε)
    (clean : CleanTests (u.list c L) law k x) (j : J) :
    Readout R P σ ((L j).chosen x) (L j).width
      (Data.screened R (fun v => color (key v))) L x := by
  let scene := fun q => Site.scene L j q u c
  have pp := (L j).pos
  have cap := (L j).cap
  have local' := (rows j).supply c pp (room.enough j)
  have row : RowsOK P ((L j).chosen x) (L j).width (ε+μ) := by
    rw [mix]
    exact (rows j).mix u.smooth.pos.le u.smooth.small W
  have pass (q : Query J) : (scene q).Pass law x ((L j).chosen x)
      (loss B k μ ε (L j).width m) := by
    exact passes alloc.legal clean (j,q)
      (u.separated c L j q W u.smooth.pos.le u.smooth.small mix) (fun _ _ => Iff.rfl)
      (rows j) pp cap room.nn (room.enough j)
  refine ⟨u.sides,local',balanced u.sides alloc x j,fun v _ => row.near pp (room.point j) v,?_⟩
  intro F bin
  let A := Data.screened R (fun v => color (key v))
  let y := fraction A ((L j).chosen x) F
  have mid : Margins P σ ((L j).chosen x) D (L j).width a
      (Site.mean law L (some j) (some j)) y (P.energy (Extension.extend ((L j).chosen x) F y)) :=
    (pass (.inl (some j,some j))).margins (pass (.inr false)) (pass (.inr true))
      local' bin rfl rfl rfl (u.shift_edge c L j _ _) (u.shift_signed c L j)
      (u.shift_anchor c L j (alloc.marginal j)) (alloc.bias j) (alloc.center x j)
      alloc.frozen cap (room.test j)
  obtain ⟨e,h,t⟩ := Scores.calibrate u.smooth conn reg local' bin (room.ice j)
    (show y = fraction A ((L j).chosen x) F from rfl) u.sides mid cap
    (row.cap (by linarith only [room.point j,pp]))
  refine ⟨y,e,rfl,h,t,?_⟩
  intro b f
  exact (pass (.inl (b,f))).upper local' bin (y := y) rfl (u.shift_edge c L j b f)
    (alloc.high b f) (room.pairs j b f)

theorem realize {n : ℕ} {F : Weight V} {z : ℝ}
    (u : Site G R P (d:ℝ) μ B key a σ)
    (conn : G.Connected) (reg : Regular G d)
    (alloc : Allocation L law P σ D a)
    (mix : P = Metric.mix R W u.smooth.pos.le u.smooth.small)
    (scale : Data.Scale B k (d:ℝ) μ m)
    (room : Room D L B k μ (1/k^2+(D.card:ℝ)*(1/(d:ℝ))) m d)
    (high : 32 ≤ k) (blocks : ∀ i, (fiber key i).card ≤ n) (small : (n:ℝ) ≤ k)
    (few : (Fintype.card J:ℝ) ≤ k^2) (many : (Fintype.card (J × Query J):ℝ) ≤ k^2)
    (supp : Metric.OnGraph G F) (zn : 0 ≤ z) (cap : ∀ v w, F.w v w ≤ z)
    (price : (n:ℝ)*z ≤ 1/k^8) :
    ∃ (color : I → Fin m) (x : ∀ i, Q i) (c : Coloring R key color),
      CleanTests (u.list c L) law k x ∧
      (∀ j, RowsOK R ((L j).chosen x) (L j).width (1/k^2+(D.card:ℝ)*(1/(d:ℝ)))) ∧
      (∀ j, RowsOK F ((L j).chosen x) (L j).width (1/k^2+(D.card:ℝ)*z)) ∧
      ∀ j, Readout R P σ ((L j).chosen x) (L j).width
        (Data.screened R (fun v => color (key v))) L x := by
  have dp := u.smooth.uniform.pos
  have kp := scale.ready.toReady.pos
  have size : VTHam.Layers.Rows.Size k n d :=
    ⟨scale.ready.toReady,high,Nat.cast_pos.mp dp,small,scale.polynomial⟩
  obtain ⟨g,c⟩ := size.finColoring reg u.smooth.uniform blocks scale.growth scale.colors
  have fit (i : J × Query J) : (u.list c L i).Sized k :=
    (u.placed c L i.1 i.2).sized u.smooth scale
  have cost : (n:ℝ)*(1/(d:ℝ)) ≤ 1/k^8 := by
    have t := (mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ k^8)).trans
      (show k*k^8 ≤ (d:ℝ) by rw [← pow_succ']; exact scale.growth)
    field_simp
    <;> linarith only [t]
  have first := rows size alloc.legal reg u.smooth.uniform.supp blocks
    (by positivity) u.smooth.uniform.cap cost L alloc.marginal few
  have last := rows size alloc.legal reg supp blocks zn cap price L alloc.marginal few
  obtain ⟨x,a,b,t⟩ := register (u.list c L) fit size.ready many alloc.legal first last
  exact ⟨g,x,c,t,a,b,readout u conn reg c alloc mix room a t⟩

end VTHam.Layers.Triples
end
end

section
/-!
# The insertion and return applications of Lemma 4(d)

The caller supplies the layer samples and cut budgets. The first
application chooses the partition of the tips and both matchings.
The second chooses the matching on the released and frozen vertices.
-/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Target
open scoped Classical

variable {V K : Type} [Fintype V] [Fintype K]
    {G Q : SimpleGraph V} {σ : V → ℝ} {J : K → SimpleGraph V}
    {U D U₀ D₀ : Finset V} {I T P : Set V} {w : Stage V}

theorem insertion (tables : Site (↑U : Set V) (↑D : Set V) I T P)
    (placement : Placement w I T) (cross : Cross σ (⨆ j, J j))
    (cover : ∀ i, w.graph i ≤ ⨆ j, J j) (q : Q ≤ ⨆ j, J j)
    (hq : valency Q = mass P) (qg : Q ≤ G)
    (first : ReceiverData G σ U U₀ (I ∪ T ∪ P) J (fun _ => 11))
    (second : ReceiverData G σ D D₀ (I ∪ T ∪ P) J (fun _ => 10)) :
    ∃ (A : Set V) (F H : SimpleGraph V), A ⊆ T ∧
      Realized G (↑U : Set V) (copies (withPairs I A P)) F ∧
      Realized G (↑D : Set V) (copies (channel I (T \ A))) H ∧
      (F ⊔ H ⊔ Q) ≤ G ∧
      Links (F ⊔ H ⊔ Q) ((↑U : Set V) ∪ (↑D : Set V) ∪ T) (I ∪ P) := by
  obtain ⟨A,sub,h₁,h₂⟩ := placement.with_pairs cross cover q hq
  have size₁ (v : V) : load (mass I) A v + mass P v ≤ 2 := by
    by_cases hp : v ∈ P
    · have hn := Set.disjoint_left.mp tables.pairs hp
      have hi : v ∉ I := fun e => hn (.inl e)
      have ha : v ∉ A := fun e => hn (.inr (sub e))
      simp [load,mass,hp,hi,ha]
    · simp only [load,mass,hp,ite_false]
      split_ifs <;> omega
  have size₂ (v : V) : load (mass I) (T \ A) v ≤ 2 := by
    simp only [load,mass]
    split_ifs <;> omega
  have allowed₁ : ∀ i, withPairs I A P i ∈ I ∪ T ∪ P := by
    rintro ((x|x)|x)
    · exact .inl (.inl x.property)
    · exact .inl (.inr (sub x.property))
    · exact .inr x.property
  have allowed₂ : ∀ i, channel I (T \ A) i ∈ I ∪ T ∪ P := by
    rintro (x|x)
    · exact .inl (.inl x.property)
    · exact .inl (.inr x.property.1)
  obtain ⟨F,hF⟩ := first.serve_free _ h₁ (copies_withPairs I A P) size₁ allowed₁
  obtain ⟨H,hH⟩ := second.serve_free _ h₂ (copies_other I T A) size₂ allowed₂
  exact ⟨A,F,H,sub,hF,hH,sup_le (sup_le hF.allowed hH.allowed) qg,
    tables.links sub hF hH hq⟩

variable [DecidableEq V] {W S : Finset V} {b : V → Bool} {m : K → ℕ}

theorem absorption (r : ReceiverData G σ U D (I ∪ (↑W : Set V)) J m)
    (pay : Paid (signed σ (fun v => 2 * mass I v)) J m)
    (sep : Disjoint I (↑W : Set V)) (frozen : W ⊆ D)
    (balance : onSide W Q b true = onSide W Q b false)
    (sign : ∀ v ∈ W, σ v = if b v then 1 else -1)
    (hp : Matching S Q) (prescribed : S ⊆ W) :
    ∃ L, Links L (↑U : Set V) (I ∪ ↑W) ∧ L ≤ G ⊔ Q ∧
      valency (endPairs L) = mass (↑U : Set V) ∧
      ∀ x ∈ S, ∀ y ∈ S, (L.Adj x y ↔ Q.Adj x y) := by
  have two (v : V) : copies (returning I W Q) v ≤ 2 := by
    rw [copies_card]
    exact_mod_cast returning_bound sep Q v
  have allowed : ∀ i, returning I W Q i ∈ I ∪ (↑W : Set V) := by
    rintro (x|x)
    · exact .inl x.1.property
    · exact .inr (frozen_inside x)
  obtain ⟨F,hF⟩ := r.serve (twin I) (frozenAt W Q) pay (copies_twin I) two
    (fun i => frozen (frozen_inside i)) (frozen_total balance sign) allowed
  obtain ⟨hl,hg,hi⟩ := returning_links hp prescribed sep r.apart hF
  exact ⟨_,hl,hg,hl.paired,fun x hx y hy => hi x (.inr (prescribed hx)) y (.inr (prescribed hy))⟩

end VTHam.Join.Cancel
end
end

section
/-!
# A6. Simultaneous prices for ordinary, cross and packing graphs

A sampled mask may also touch frozen points on either shore. Its price
uses the extension for the receiver, with no change of that extension
between supports.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers

namespace VTHam.Layers.Sampling
open Extension

variable {V : Type} [Fintype V] {G M T : SimpleGraph V}
  {R P : Weight V} {d μ τ k b c rscale p e : ℝ}
  {U S B C D : Finset V} {x y : V → ℝ}

structure Region (M : SimpleGraph V) (S B C D : Finset V) : Prop where
  points : S ⊆ B ∪ C ∪ D
  arcs : ∀ v w, v ∈ S → w ∈ S → M.Adj v w →
    (v ∈ B ∧ w ∈ C) ∨ (w ∈ B ∧ v ∈ C) ∨ v ∈ D ∨ w ∈ D

lemma indicator (P : Weight V) (B C : Finset V) (F : V → ℝ) :
    variation P B C F = ∑ v, ∑ w, P.w v w * (sel B v * sel C w) * gap F v w := by
  rw [variation,integral,← sum_sel B]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_sel C,Finset.mul_sum]
  exact sum_congr rfl fun w _ => by unfold gap; ring

lemma flip (P : Weight V) (B C : Finset V) (F : V → ℝ) :
    variation P B C F = variation P C B F := by
  rw [variation,variation,integral,integral,sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ =>
    by rw [P.symm,abs_sub_comm]

lemma Region.bound (r : Region M S B C D) (P : Weight V) (F : V → ℝ) (lp : 0 < rscale) :
    cost P M S rscale F ≤ (variation P B C F + variation P D univ F)/rscale := by
  have eq : 2*(variation P B C F + variation P D univ F) =
      variation P B C F + variation P C B F +
      (variation P D univ F + variation P univ D F) := by
    rw [flip P C B,flip P univ D]
    ring
  rw [cost,show (variation P B C F + variation P D univ F)/rscale =
      2*(variation P B C F + variation P D univ F)/(2*rscale) from
    (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm,eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [indicator,← sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  have a := sel_nn B v
  have b := sel_nn B w
  have c := sel_nn C v
  have d := sel_nn C w
  have e := sel_nn D v
  have f := sel_nn D w
  have p := P.nn v w
  have g := gap_nn F v w
  have all (h : v ∈ S) (t : w ∈ S) (a' : M.Adj v w) :
      1 ≤ sel B v*sel C w + sel C v*sel B w + (sel D v + sel D w) := by
    rcases r.arcs v w h t a' with pair|pair|hv|hw
    · rw [show sel B v = 1 by simp [sel,pair.1],show sel C w = 1 by simp [sel,pair.2]]
      linarith only [mul_nonneg c b,e,f]
    · rw [show sel C v = 1 by simp [sel,pair.2],show sel B w = 1 by simp [sel,pair.1]]
      linarith only [mul_nonneg a d,e,f]
    · rw [show sel D v = 1 by simp [sel,hv]]
      linarith only [mul_nonneg a d,mul_nonneg c b,f]
    rw [show sel D w = 1 by simp [sel,hw]]
    linarith only [mul_nonneg a d,mul_nonneg c b,e]
  simp only [show sel univ v = 1 by simp [sel],show sel univ w = 1 by simp [sel],
    mul_one,one_mul,Mask]
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (all h.1 h.2.1 h.2.2) p) g]
  rw [zero_mul]
  positivity

lemma variation_cover (P : Weight V) (F : V → ℝ) {A B C : Finset V}
    (h : A ⊆ B ∪ C) :
    variation P A univ F ≤ variation P B univ F + variation P C univ F := by
  let f (v) := rowGap P F v
  have nn (v) : 0 ≤ f v := sum_nonneg fun w _ => mul_nonneg (P.nn _ _) (abs_nonneg _)
  have le := sum_le_sum_of_subset_of_nonneg h (f := f) (fun v _ _ => nn v)
  exact le.trans (le_trans (le_add_of_nonneg_right
    (sum_nonneg (s := B ∩ C) (fun v _ => nn v))) (show (∑ v ∈ B ∪ C, f v) + (∑ v ∈ B ∩ C, f v) =
      (∑ v ∈ B, f v) + ∑ v ∈ C, f v from sum_union_inter).le)

lemma ice (P : Weight V) (F : V → ℝ) (D : Finset V) (r : ℝ) :
    variation P D univ F ≤ Extension.frozenCost P D F r :=
  sum_le_sum fun _ _ => le_add_of_nonneg_left (abs_nonneg _)

lemma bill (sample : Support G R P M S τ rscale k T) (reg : Region M S B C D)
    (sm : Smoothing G R P d μ) (receiver : Receiver P U x y p e)
    (l : Compatible P U p B b) (r : Compatible P U p C c)
    (left : Upper P U x y B univ b 1) (right : Upper P U x y C univ c 1)
    (pair : Upper P U x y B C b c)
    (small : τ ≤ b+c) (tn : 0 ≤ τ) (lp : 0 < rscale) (ks : 1 ≤ k)
    (cap : b ≤ 1) (frozen : variation P D univ (Extension.extend U x y) ≤ b*c*(e/p)) :
    Paper.price T (Extension.extend U x y) ≤
      k * (412*(b*c/rscale) + 16000*quarter k*(b+c))*(e/p) := by
  let F := Extension.extend U x y
  let E := e/p
  have bin : Binary F := extend_binary receiver.bin
  have en : 0 ≤ E := div_nonneg receiver.nonneg receiver.pos.le
  have qn := (quarter_pos sample.positive).le
  have up : cost P M S rscale F ≤ 206*(b*c/rscale)*E := by
    refine (reg.bound P F lp).trans ?_
    have bound : variation P B C F + variation P D univ F ≤ 206*b*c*E := by
      unfold F E
      linarith only [receiver.pair_bound l r pair,frozen]
    exact (div_le_div_of_nonneg_right bound lp.le).trans_eq (by ring)
  have v : variation P S univ F ≤ 206*(b+c)*E := by
    have cover := (variation_cover P F reg.points).trans
      (add_le_add (variation_cover P F (show B ∪ C ⊆ B ∪ C from Subset.rfl)) frozen)
    have le : b*c*E ≤ c*E :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left r.nn cap) en
    unfold F at cover
    unfold F E
    unfold E at le en
    linarith only [cover,receiver.massCut l left,receiver.massCut r right,le,
      mul_nonneg l.nn en]
  have chargeUp : charge R P S τ F ≤ 16000*(b+c)*E := by
    have res := (residual_bound bin sm.lower S).trans
      (mul_le_mul_of_nonneg_left v (by norm_num))
    have aux := mul_le_mul_of_nonneg_left receiver.global_bounds.1 tn
    have u := mul_le_mul_of_nonneg_right small en
    have t := mul_nonneg (add_nonneg l.nn r.nn) en
    change τ * P.energy F ≤ τ * (67*E) at aux
    unfold charge
    linarith only [res,aux,u,t]
  have raw := (abs_le.mp (sample.cut _ bin)).2
  have costNN : 0 ≤ 206*(b*c/rscale)*E := by have := l.nn; have := r.nn; positivity
  rw [mul_assoc k _ (e/p),mul_comm k,← div_le_iff₀ sample.positive]
  change Paper.price T F / k ≤ (412*(b*c/rscale) + 16000*quarter k*(b+c))*E
  linarith only [raw,up,mul_le_mul_of_nonneg_left up qn,
    mul_le_mul_of_nonneg_left chargeUp qn,mul_le_of_le_one_left costNN (quarter_small ks)]

def iceRate (D : Finset V) (d μ p : ℝ) :=
  67*((D.card:ℝ)*((1+8/p)*100000/(μ*d))+4*μ)

theorem ice_price {n : ℕ} {A : V → V → ℝ}
    (sm : Smoothing G R P (n:ℝ) μ) (conn : G.Connected) (reg : Regular G n)
    (W : Weight V) (mix : P = Metric.mix R W sm.pos.le sm.small)
    (l : Extension.Local A U R p) (h : Receiver P U x y p e)
    (eq : y = fraction A U x) (out : Disjoint U D) :
    ∃ z, Extension.frozenCost P D (Extension.extend U x y) z ≤
      iceRate D n μ p * (e/p) := by
  let F := Extension.extend U x y
  obtain ⟨z,bit,near⟩ := sm.commonBit conn reg (extend_binary (y := y) (U := U) h.bin)
  have le := Extension.frozen l h.bin bit sm.pos.le sm.small W eq rfl near out
  rw [← mix] at le
  have pp := h.pos
  have mp := sm.pos
  have dp := sm.uniform.pos
  let c := (D.card:ℝ)*((1+8/p)*100000/(μ*n))+4*μ
  have cn : 0 ≤ c := by unfold c; positivity
  refine ⟨z,le.trans ?_⟩
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h.global_bounds.1 cn).trans_eq ?_)
  · unfold c
    ring
  unfold c iceRate
  ring

lemma ice_cost (P : Weight V) (F : V → ℝ) (D : Finset V) (z : ℝ) :
    (∑ v ∈ D, |F v-z|) ≤ Extension.frozenCost P D F z :=
  sum_le_sum fun v _ => le_add_of_nonneg_right
    (sum_nonneg fun w _ => mul_nonneg (P.nn _ _) (abs_nonneg _))

end VTHam.Layers.Sampling
end
end

section
/-!
# A7. Degree sums and the cost of a cut

Each internal edge is counted in both directions. Each crossing edge
contributes once to the paper price.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers

namespace VTHam.Layers.Incidence
open Extension Sampling

variable {V : Type} [Fintype V] {U S : Finset V} {G J : SimpleGraph V}
  {P R : Weight V} {p q e d μ τ k : ℝ} {x y σ : V → ℝ}

def count (J : SimpleGraph V) (v w : V) : ℝ := if J.Adj v w then 1 else 0
def ordered (J : SimpleGraph V) (S : Finset V) :=
  ∑ v ∈ S, ∑ w ∈ S, count J v w

lemma degree (J : SimpleGraph V) (v : V) :
    (∑ w, count J v w) = ((J.neighborSet v).ncard:ℝ) := by
  have eq : (↑(univ.filter (J.Adj v)) : Set V) = J.neighborSet v := by ext; simp
  rw [← eq,Set.ncard_coe_finset]
  simp only [count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma slice (sub : S ⊆ U) (f : V → ℝ) :
    (∑ v ∈ U, sel S v * f v) = ∑ v ∈ S, f v := by
  simp only [sel,ite_mul,zero_mul,one_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]

lemma cut_matrix (M : V → V → ℝ) (sym : ∀ v w, M v w = M w v) (sub : S ⊆ U) :
    (∑ v ∈ U, ∑ w ∈ U, M v w * gap (sel S) v w) =
      2*((∑ v ∈ S, ∑ w ∈ U, M v w) - ∑ v ∈ S, ∑ w ∈ S, M v w) := by
  have l : (∑ v ∈ U, ∑ w ∈ U, sel S v * M v w) =
      ∑ v ∈ S, ∑ w ∈ U, M v w := by
    simp only [← Finset.mul_sum,slice sub]
  have r : (∑ v ∈ U, ∑ w ∈ U, sel S w * M v w) =
      ∑ v ∈ S, ∑ w ∈ U, M v w := by
    rw [sum_comm,← l]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [sym]
  have both : (∑ v ∈ U, ∑ w ∈ U, sel S v * (sel S w * M v w)) =
      ∑ v ∈ S, ∑ w ∈ S, M v w := by
    simp only [← Finset.mul_sum,slice sub]
  have eq (v w) : M v w * gap (sel S) v w = sel S v*M v w + sel S w*M v w -
      2*(sel S v*(sel S w*M v w)) := by
    by_cases a : v ∈ S <;> by_cases b : w ∈ S <;> norm_num [a,b,gap,sel] <;> ring
  have h : (∑ v ∈ U, ∑ w ∈ U, 2*(sel S v*(sel S w*M v w))) =
      2*(∑ v ∈ S, ∑ w ∈ S, M v w) := by
    rw [← both]
    simp only [Finset.mul_sum]
  simp only [eq,sum_sub_distrib,sum_add_distrib,l,r,h]
  ring

lemma cut_price (J : SimpleGraph V) (S : Finset V) :
    Paper.price J (sel S) + ordered J S = ∑ v ∈ S, ((J.neighborSet v).ncard:ℝ) := by
  have sym (v w) : count J v w = count J w v := by unfold count; rw [J.adj_comm]
  have h := cut_matrix (count J) sym (subset_univ S)
  simp only [degree] at h
  have eq : Paper.price J (sel S) =
      (∑ v, ∑ w, count J v w * gap (sel S) v w)/2 := by
    simp only [Paper.price,count,gap,ite_mul,zero_mul,one_mul]
  rw [eq,h,ordered]
  ring

lemma cut_weight (P : Weight V) (sub : S ⊆ U) :
    variation P U U (sel S) =
      2*((∑ v ∈ S, P.mass v U) - ∑ v ∈ S, P.mass v S) :=
  cut_matrix P.w P.symm sub

lemma energy_low (h : Receiver P U (sel S) y p e) (sub : S ⊆ U)
    (rows : ∀ v ∈ S, p*(1-q) ≤ P.mass v U)
    (sparse : (∑ v ∈ S, P.mass v S) ≤ 17*q*p*S.card) :
    (1-18*q)*(S.card:ℝ) ≤ e := by
  have hi : (S.card:ℝ)*(p*(1-q)) ≤ ∑ v ∈ S, P.mass v U := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum rows
  have eq := (cut_weight P sub).symm.trans h.energy
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [eq,sparse,hi]

lemma full_mass (sm : Smoothing G R P d μ) (v : V) (hv : v ∈ U) :
    mass P ⊤ U v = P.mass v U := by
  have no := sm.support v v (G.loopless.irrefl v)
  rw [Sampling.mass,Weight.mass,← sum_sel U]
  refine sum_congr rfl fun w _ => ?_
  by_cases e : v = w
  · subst w; simp [Mask,no]
  by_cases q : w ∈ U <;> simp [Mask,hv,e,q,sel]


variable {sm : Smoothing G R P d μ} {a : Choice sm τ}
    {s : Calibrated P σ U p} {z : ↥(arcs P U σ) → Bool}

lemma price_low (sample : InternalSample a s k z) (h : Receiver P U x y p e)
    (up : Upper P U x y U univ p 1) :
    (1-15265*quarter k)*e ≤ Paper.price (graph z s.sides) x / k := by
  have le := (abs_le.mp (Frame.cost sample.controls
    (extend_binary (y := y) (U := U) h.bin))).1
  have eq : (a.frame U σ).edges.energy (normalized k z) (Extension.extend U x y) =
      (a.frame U σ).edges.energy (normalized k z) x := by
    change (ori P U σ).energy (normalized k z)
      (Ten.Layers.restrict U (Extension.extend U x y)) =
      (ori P U σ).energy (normalized k z) (Ten.Layers.restrict U x)
    rw [Choice.restrict_eq (f := Extension.extend U x y) (g := x)
      (fun v hv => by simp [Extension.extend,hv])]
  rw [sampled_price a s.sides sample.pos z h.bin]
  rw [eq,a.base_ext s.sides h] at le
  linarith only [le,mul_le_mul_of_nonneg_left (a.base_grade s.sides h up sample.rate)
    (quarter_pos sample.pos).le]

lemma boundary (sample : InternalSample a s k z) (sub : S ⊆ U)
    (low : ∀ v ∈ S, p*(1-q) ≤ P.mass v U)
    (sparse : (∑ v ∈ S, P.mass v S) ≤ 17*q*p*S.card) (qn : 0 ≤ q) :
    (1-15265*quarter k-18*q)*S.card ≤ Paper.price (graph z s.sides) (sel S) / k := by
  obtain ⟨y,e,h,_,up⟩ := s.inspect _ (sel_binary S)
  have non : 0 ≤ 1-15265*quarter k := by linarith only [sample.small]
  refine le_trans ?_ (price_low sample h up)
  have le := mul_le_mul_of_nonneg_left (energy_low h sub low sparse) non
  linarith only [le,mul_nonneg (mul_nonneg qn (quarter_pos sample.pos).le)
      (Nat.cast_nonneg (α := ℝ) S.card)]

lemma upper_degree (sample : InternalSample a s k z) (v : V) (hv : v ∈ U)
    (high : P.mass v U ≤ p*(1+q)) (qs : q ≤ 1) :
    ((graph z s.sides).neighborSet v).ncard / k ≤ 1+q+162*quarter k := by
  have h := (abs_le.mp (sample.support.degree sm a.small v)).2
  rw [full_mass sm v hv] at h
  have row : P.mass v U/p ≤ 1+q := (div_le_iff₀ s.pos).mpr
    (high.trans_eq (mul_comm _ _))
  linarith only [h,row,mul_le_mul_of_nonneg_left (row.trans (by linarith only [qs] : 1+q ≤ 2))
    (quarter_pos sample.pos).le]

theorem internal (sample : InternalSample a s k z) (sub : S ⊆ U)
    (near : ∀ v ∈ S, |P.mass v U-p| ≤ q*p)
    (sparse : (∑ v ∈ S, P.mass v S) ≤ 17*q*p*S.card)
    (qn : 0 ≤ q) (qs : q ≤ 1) (step : q ≤ quarter k) :
    ordered (graph z s.sides) S ≤ 16000 * k * quarter k * S.card := by
  let J := graph z s.sides
  have low : ∀ v ∈ S, p*(1-q) ≤ P.mass v U := fun v hv => by
    linarith only [(abs_le.mp (near v hv)).1]
  have high : ∀ v ∈ S, P.mass v U ≤ p*(1+q) := fun v hv => by
    linarith only [(abs_le.mp (near v hv)).2]
  have deg : (∑ v ∈ S, ((J.neighborSet v).ncard:ℝ)) / k ≤
      (S.card:ℝ)*(1+q+162*quarter k) := by
    rw [Finset.sum_div,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun v hv => upper_degree sample v (sub hv) (high v hv) qs
  rw [← cut_price,add_div] at deg
  have le := boundary sample sub low sparse qn
  have diff : ordered J S / k ≤ 16000 * quarter k * S.card := by
    have sn := Nat.cast_nonneg (α := ℝ) S.card
    change _ ≤ Paper.price J (sel S) / k at le
    linarith only [deg,le,mul_le_mul_of_nonneg_right step sn,mul_nonneg (quarter_pos sample.pos).le sn]
  exact ((div_le_iff₀ sample.pos).mp diff).trans_eq (by ring)

end VTHam.Layers.Incidence
end
end

section
/-!
Reference matchings on arbitrary requests of a placement. The two
mixed requests yield one bijective matching of the complete layers.
All edge statements are relative to a specified support graph.
-/

namespace VTHam.Widths

noncomputable section

open SimpleGraph Exits
open scoped Classical

variable {ℓ : ℕ} {V : Type*} {p : Placement ℓ V}
  {J : Request ℓ → SimpleGraph V} {G H : SimpleGraph V} {S : Set V}

lemma matching_iff : MatchingOn H S ↔ Join.Cancel.valency H = Join.Cancel.mass S := by
  constructor
  · intro h
    funext v
    rw [Join.Cancel.valency, h, Join.Cancel.mass]
    split <;> simp
  · intro h v
    have e := congrFun h v
    rw [Join.Cancel.valency, Join.Cancel.mass] at e
    split at e <;> split <;> first | contradiction | omega

structure References (p : Placement ℓ V) (J : Request ℓ → SimpleGraph V) where
  matchGraph : Request ℓ → SimpleGraph V
  sub : ∀ r, matchGraph r ≤ J r
  matching : ∀ r, MatchingOn (matchGraph r) (p.layer r)
  side : ∀ r ⦃x y⦄, (J r).Adj x y → p.side x ≠ p.side y

namespace References

theorem of_valency
    (choices : ∀ r, ∃ F, F ≤ J r ∧ Join.Cancel.valency F = Join.Cancel.mass (p.layer r))
    (side : ∀ r ⦃x y⦄, (J r).Adj x y → p.side x ≠ p.side y) :
    Nonempty (References p J) := by
  choose R sub mat using choices
  exact ⟨R,sub,fun r => matching_iff.mpr (mat r),side⟩

variable (R : References p J)

lemma degree (r : Request ℓ) :
    Join.Cancel.valency (R.matchGraph r) = Join.Cancel.mass (p.layer r) :=
  matching_iff.mp (R.matching r)

lemma diagonal {U : Finset (Slot ℓ)} (hu : 0 < U.card) :
    MatchingOn (R.matchGraph (Request.diag hu)) (p.zone U) := by
  rw [← p.zone_diag hu]
  exact R.matching _

variable [Finite V]

lemma paired {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card)
    (edges : ∀ o, R.matchGraph (Request.opposite hu eq o) ≤ G) :
    Paired G (p.zone U) (p.zone W) := by
  apply Paired.of_signs p.side
  intro t
  let r := Request.opposite hu eq t
  let D := R.matchGraph r
  have hd : MatchingOn D (p.layer r) := R.matching _
  have split : p.layer r = Exits.signed (p.zone U) p.side t ∪
      Exits.signed (p.zone W) p.side (!t) := by
    rw [p.layer_opposite]
    ext v
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Exits.signed]
    cases p.side v <;> cases t <;> simp
  have turn ⦃x y : V⦄ (e : D.Adj x y) : p.side x ≠ p.side y :=
    R.side _ (R.sub r e)
  apply Paired.of_unique D (edges t)
  · intro x hx
    have h : x ∈ p.layer r := by rw [split]; exact .inl hx
    obtain ⟨y,e,unique⟩ := hd.unique h
    have hy := hd.inside e.symm
    rw [split] at hy
    exact ⟨y, ⟨hy.resolve_left (fun he => turn e (hx.2.trans he.2.symm)),e⟩,
      fun _ he => unique _ he.2⟩
  · intro y hy
    have h : y ∈ p.layer r := by rw [split]; exact .inr hy
    obtain ⟨x,e,unique⟩ := hd.unique h
    have hx := hd.inside e.symm
    rw [split] at hx
    exact ⟨x, ⟨hx.resolve_right (fun he => turn e (hy.2.trans he.2.symm)),e.symm⟩,
      fun _ he => unique _ he.2.symm⟩

end References
end
end VTHam.Widths
end

section
/-!
# A7. The first moments of a small-set extension

The screen can depend on the allocation. It is symmetric because it
only removes pairs of equal colours. The first moments are compared by
summing its rows in the opposite order.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers

namespace VTHam.Layers.Small
open Extension Triples

variable {V : Type} [Fintype V] {A : V → V → ℝ} {P R : Weight V}
  {S U : Finset V} {p δ q s : ℝ} {y : V → ℝ}

structure Cloud (U : Finset V) (A : V → V → ℝ) (p δ : ℝ) : Prop where
  pos : 0 < p
  cap : p ≤ 1
  dn : 0 ≤ δ
  ds : δ ≤ 1
  nn : ∀ v w, 0 ≤ A v w
  symm : ∀ v w, A v w = A w v
  whole : ∀ v, 1-δ/4 ≤ density A univ v ∧ density A univ v ≤ 1
  inside : ∀ v, |density A U v-p| ≤ δ/4*p

structure Moments (U : Finset V) (p s δ : ℝ) (y : V → ℝ) : Prop where
  lower : (1-δ)*s ≤ p*∑ v, y v
  upper : p*(∑ v, y v) ≤ 2*s
  inner : ∑ v ∈ U, y v ≤ (1+δ)*s

lemma selected (A : V → V → ℝ) (sub : S ⊆ U) (v : V) :
    (∑ a ∈ U, A v a * sel S a) = density A S v := by
  refine Eq.trans (sum_congr rfl (fun a _ =>
    show A v a * sel S a = if a ∈ S then A v a else 0 by
      by_cases h : a ∈ S <;> simp [sel,h])) ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  rfl

namespace Cloud
variable (h : Cloud U A p δ)
include h

lemma lo (v : V) : p*(1-δ/4) ≤ density A U v := by
  linarith only [(abs_le.mp (h.inside v)).1]

lemma hi (v : V) : density A U v ≤ p*(1+δ/4) := by
  linarith only [(abs_le.mp (h.inside v)).2]

lemma min (v : V) : p/2 ≤ density A U v := by
  linarith only [h.lo v,mul_le_mul_of_nonneg_left h.ds h.pos.le,h.pos]

lemma max (v : V) : density A U v ≤ 2*p := by
  linarith only [h.hi v,mul_le_mul_of_nonneg_left h.ds h.pos.le,h.pos]

lemma nz (v : V) : 0 < density A U v := (half_pos h.pos).trans_le (h.min v)

lemma raw (sub : S ⊆ U) (v : V) :
    density A U v * fraction A U (sel S) v = density A S v := by
  rw [fraction,selected A sub,mul_div_cancel₀ _ (h.nz v).ne']

lemma reverse (sub : S ⊆ U) (B : Finset V) :
    (∑ v ∈ B, density A U v * fraction A U (sel S) v) = ∑ v ∈ S, density A B v := by
  simp only [h.raw sub]
  unfold density
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => h.symm _ _

lemma moments (sub : S ⊆ U) : Moments U p S.card δ (fraction A U (sel S)) := by
  let y := fraction A U (sel S)
  have yn (v) : 0 ≤ y v :=
    div_nonneg (sum_nonneg fun w _ => mul_nonneg (h.nn v w) (sel_nn _ _)) (h.nz v).le
  have sn : 0 ≤ (S.card:ℝ) := Nat.cast_nonneg _
  have left : (1-δ/4)*S.card ≤ p*(1+δ/4)*(∑ v, y v) := by
    rw [mul_comm _ (S.card:ℝ),← nsmul_eq_mul,← sum_const,Finset.mul_sum]
    refine le_trans (sum_le_sum fun v _ => (h.whole v).1) ?_
    rw [← h.reverse sub]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h.hi v) (yn v)
  have right : p/2*(∑ v, y v) ≤ (S.card:ℝ) := by
    rw [Finset.mul_sum]
    refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h.min v) (yn v)) ?_
    change (∑ v, density A U v * fraction A U (sel S) v) ≤ _
    rw [h.reverse sub]
    simpa using (sum_le_sum (s := S) fun v _ => (h.whole v).2)
  have inner : p*(1-δ/4)*(∑ v ∈ U, y v) ≤ p*(1+δ/4)*(S.card:ℝ) := by
    rw [Finset.mul_sum,mul_comm _ (S.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h.lo v) (yn v)) ?_
    change (∑ v ∈ U, density A U v * fraction A U (sel S) v) ≤ _
    rw [h.reverse sub]
    exact sum_le_sum fun v _ => h.hi v
  have ds := mul_nonneg h.dn sn
  change Moments U p S.card δ y
  refine ⟨?_,by linarith only [right],?_⟩
  · linarith only [left,ds,mul_le_mul_of_nonneg_left right h.dn]
  have high : 0 < 1-δ/4 := by linarith only [h.ds]
  apply le_of_mul_le_mul_left _ (mul_pos h.pos high)
  linarith only [inner,mul_nonneg h.pos.le ds,
    mul_le_mul_of_nonneg_left h.ds (mul_nonneg h.pos.le ds)]

end Cloud

theorem cloud_screen {I : Type} [Fintype I] {m : ℕ} {key : V → I} {color : I → Fin m}
    (rows : RowsOK R U p s) (c : Coloring R key color) (pp : 0 < p) (cap : p ≤ 1)
    (dn : 0 ≤ δ) (ds : δ ≤ 1) (sn : 0 ≤ s) (tiny : s + 2/(m:ℝ) ≤ δ/4*p) :
    Cloud U (Data.screened R (fun v => color (key v))) p δ := by
  have enough : s + 2/(m:ℝ) ≤ p/2 := by
    linarith only [tiny,mul_le_mul_of_nonneg_right ds pp.le,pp]
  have h := rows.supply c pp enough
  refine ⟨pp,cap,dn,ds,h.nn,?_,?_,fun v => (rows.screen c v).trans tiny⟩
  · intro v w
    simp only [Data.screened,ne_eq,eq_comm,R.symm v w]
  intro v
  have all : RowsOK R univ 1 0 := fun x => by simp [Weight.mass,R.stochastic]
  have a := (abs_le.mp (all.screen c v)).1
  exact ⟨by linarith only [a,tiny,sn,mul_le_of_le_one_right (by positivity : 0 ≤ δ/4) cap],
    (sum_le_sum fun w _ => h.below v w).trans_eq (R.stochastic v)⟩

def linear (P : Weight V) (U : Finset V) (y : V → ℝ) :=
  ∑ v ∈ U, P.mass v U * y v

def prod (P : Weight V) (U : Finset V) (y : V → ℝ) :=
  ∑ v ∈ U, ∑ w ∈ U, P.w v w * y v * y w

lemma quadratic (P : Weight V) (U : Finset V) (y : V → ℝ) :
    mixed P U U y = 2*linear P U y - 2*prod P U y := by
  have l : (∑ v ∈ U, ∑ w ∈ U, P.w v w*y v) = linear P U y := by
    simp only [linear,Weight.mass,Finset.sum_mul]
  have r : (∑ v ∈ U, ∑ w ∈ U, P.w v w*y w) = linear P U y := by
    rw [sum_comm,← l]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [P.symm]
  have eq : mixed P U U y = (∑ v ∈ U, ∑ w ∈ U, P.w v w*y v) +
      (∑ v ∈ U, ∑ w ∈ U, P.w v w*y w) - 2*prod P U y := by
    simp only [mixed,integral,prod,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold K; ring
  rw [eq,l,r]
  ring

lemma whole_linear (P : Weight V) (y : V → ℝ) : linear P univ y = ∑ v, y v := by
  simp only [linear,Weight.mass,P.stochastic,one_mul]

end VTHam.Layers.Small
end
end

section
/-!
# A4. The finite permutation law

The two shores may have separate input keys or share a permutation.
When they share one, the two positions of any actual edge are different
and the two sets of allowed labels are disjoint. Frozen points have no
allowed label.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Sample VT73.Orientation
open VT73.Nine VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Simplified VT73.Selection

namespace VTHam.Layers.Triples
open Scores

variable {V I J Z : Type} [Fintype V] [Fintype I] [Fintype J] [Fintype Z]
   {P : Weight V} {D : Finset V} {key : V → I} {a : V → V} {σ : V → ℝ}

def block (D : Finset V) (a : V → V) (u : V) := Dᶜ.filter fun v => a v = u

structure Deck (P : Weight V) (J Z : Type) [Fintype Z] (key : V → I)
    (a : V → V) (σ : V → ℝ) (D : Finset V) where
  label : V → Z
  target : J → V → Finset Z
  width : J → ℝ
  pos : ∀ j, 0 < width j
  cap : ∀ j, width j ≤ 1
  exact_size : ∀ j v, ((target j v).card:ℝ) = width j * (Fintype.card Z:ℝ)
  large : 1025 ≤ (Fintype.card Z:ℝ)
  balance : ∑ v ∈ D, σ v = 0
  key_root : ∀ v, key (a v) = key v
  sign_root : ∀ v, σ (a v) = σ v
  same : ∀ j v, target j (a v) = target j v
  bijective : ∀ u, (block D a u).Nonempty →
    Set.BijOn label (↑(block D a u) : Set V) Set.univ
  distinct : ∀ v w, 0 < P.w v w → v ∉ D → w ∉ D → key v = key w →
    label v ≠ label w ∧ ∀ i j, Disjoint (target i v) (target j w)

namespace Deck

variable (t : Deck P J Z key a σ D)

abbrev X (I Z : Type) := fun _ : I => Z
abbrev Trial (I Z : Type) := fun _ : I => Equiv.Perm Z

def set (j : J) (x : ∀ i, Trial I Z i) :=
  univ.filter fun v => v ∉ D ∧ x (key v) (t.label v) ∈ t.target j v

def layer (j : J) : Window (Trial I Z) key where
  width := t.width j
  pos := t.pos j
  cap := t.cap j
  chosen := t.set j
  dep := by
    intro v x y eq
    simp only [set,sel,mem_filter,eq _ (mem_singleton_self _)]

def chance (I Z : Type) [Fintype Z] := Shuffle.law (X I Z)

lemma prob (j : J) (v : V) :
    Shuffle.fraction (t.target j v) = t.width j := by
  have cp : 0 < (Fintype.card Z:ℝ) := by linarith only [t.large]
  rw [Shuffle.fraction,t.exact_size,mul_div_cancel_right₀ _ cp.ne']

lemma chosen (j : J) (x : ∀ i, Trial I Z i) (v : V) :
    sel ((t.layer j).chosen x) v =
      if v ∈ D then 0 else sel (t.target j v) (x (key v) (t.label v)) := by
  by_cases h : v ∈ D <;> simp [layer,set,sel,h]

lemma marginal (j : J) : (t.layer j).Marginal (chance I Z) D := by
  intro v
  change E (chance I Z) (fun x => sel ((t.layer j).chosen x) v) =
    t.width j*(1-sel D v)
  by_cases h : v ∈ D
  · simp only [t.chosen,h,ite_true]
    unfold chance
    rw [E_const (Shuffle.valid (X I Z))]
    simp [sel,h]
  simp only [t.chosen,if_neg h,show sel D v = 0 by simp [sel,h],sub_zero,mul_one]
  exact (Shuffle.marginal (X := X I Z) (i := key v) (t.label v) (t.target j v)).trans
    (t.prob j v)

lemma law_valid : ∀ i, chance I Z i ∈ laws (Trial I Z i) := Shuffle.valid _

private lemma rate {n M q : ℝ} (big : 1025 ≤ n) (qn : 0 ≤ q) (eq : (n-1)*M = n*q) :
    q ≤ M ∧ M ≤ q + q/1024 := by
  have pos : 0 < n-1 := by linarith only [big]
  constructor <;> apply le_of_mul_le_mul_left _ pos
  · linarith only [eq,qn]
  linarith only [eq,mul_le_mul_of_nonneg_right big qn]

def joint (b c : Option J) (v w : V) := Site.mean (chance I Z) t.layer b c v w

lemma pair (i j : J) (v w : V) (edge : 0 < P.w v w) :
    t.width i*t.width j * (1-incident D v w) ≤ t.joint (some i) (some j) v w ∧
    t.joint (some i) (some j) v w ≤ t.width i*t.width j + t.width i*t.width j/1024 := by
  have q := mul_pos (t.pos i) (t.pos j)
  change t.width i*t.width j * (1-incident D v w) ≤
    E (chance I Z) (fun x => sel ((t.layer i).chosen x) v*sel ((t.layer j).chosen x) w) ∧
    E (chance I Z) (fun x => sel ((t.layer i).chosen x) v*sel ((t.layer j).chosen x) w) ≤ _
  have valid : ∀ i, chance I Z i ∈ laws (Trial I Z i) := Shuffle.valid (X I Z)
  by_cases nv : v ∈ D
  · simp only [t.chosen,nv,ite_true,zero_mul,E_const valid]
    rw [incident,show sel D v = 1 by simp [sel,nv]]
    constructor <;> linarith only [q,mul_nonneg q.le (sel_nn D w)]
  by_cases nw : w ∈ D
  · simp only [t.chosen,nw,ite_true,mul_zero,E_const valid]
    simp only [incident,sel,nv,nw,ite_true,ite_false]
    constructor <;> linarith only [q]
  rw [incident,show sel D v = 0 by simp [sel,nv],show sel D w = 0 by simp [sel,nw]]
  simp only [t.chosen,if_neg nv,if_neg nw,add_zero,sub_zero,mul_one]
  by_cases same : key v = key w
  · obtain ⟨ne,dis⟩ := t.distinct v w edge nv nw same
    rw [show (fun x : ∀ i, Trial I Z i =>
        sel (t.target i v) (x (key v) (t.label v)) *
        sel (t.target j w) (x (key w) (t.label w))) =
      (fun x : ∀ i, Trial I Z i =>
        sel (t.target i v) (x (key v) (t.label v)) *
        sel (t.target j w) (x (key v) (t.label w))) by rw [same]]
    refine rate t.large q.le ?_
    have eq := Shuffle.without_replacement (X := X I Z) (i := key v) ne (dis i j)
    rw [t.exact_size,t.prob] at eq
    exact eq.trans (by ring)
  have eq := Shuffle.independent (X := X I Z) same (t.label v) (t.label w)
    (t.target i v) (t.target j w)
  rw [t.prob,t.prob] at eq
  exact ⟨eq.ge,eq.le.trans (le_add_of_nonneg_right (by positivity))⟩

lemma bias (j : J) :
    Bias P (Site.mean (chance I Z) t.layer (some j) (some j)) D (t.layer j).width := by
  constructor
  · intro v w h
    change (t.width j)^2 - t.joint (some j) (some j) v w ≤ (t.width j)^2 * incident D v w
    linarith only [(t.pair j j v w h).1]
  intro v w h
  change t.joint (some j) (some j) v w - (t.width j)^2 ≤ (t.width j)^2/1024
  linarith only [(t.pair j j v w h).2]

lemma high (i j : Option J) (v w : V) (edge : 0 < P.w v w) :
    Site.mean (chance I Z) t.layer i j v w ≤
      2*((plus t.layer i).width*(plus t.layer j).width) := by
  have marginal (b : J) (x : V) :
      E (chance I Z) (fun s => sel ((t.layer b).chosen s) x) ≤ t.width b := by
    refine (t.marginal b x).trans_le ?_
    exact mul_le_of_le_one_right (t.pos b).le (sub_le_self _ (sel_nn _ _))
  rcases i with _|i <;> rcases j with _|j
  · change E (chance I Z) (fun _ => sel (univ : Finset V) v * sel (univ : Finset V) w) ≤ 2*(1*1)
    unfold chance
    rw [E_const (Shuffle.valid (X I Z))]
    norm_num [sel]
  · change E (chance I Z) (fun s => sel univ v * sel ((t.layer j).chosen s) w) ≤
      2*(1*t.width j)
    simp only [show sel univ v = 1 by simp [sel],one_mul]
    linarith only [marginal j w,t.pos j]
  · change E (chance I Z) (fun s => sel ((t.layer i).chosen s) v * sel univ w) ≤
      2*(t.width i*1)
    simp only [show sel univ w = 1 by simp [sel],mul_one]
    linarith only [marginal i v,t.pos i]
  exact (t.pair i j v w edge).2.trans
    (show t.width i*t.width j + t.width i*t.width j/1024 ≤ 2*(t.width i*t.width j)
      by linarith only [mul_pos (t.pos i) (t.pos j)])

lemma fixed (j : J) (x : ∀ i, Trial I Z i) (u : V) :
    ∑ v ∈ block D a u, (sel ((t.layer j).chosen x) v - t.width j) = 0 := by
  rcases (block D a u).eq_empty_or_nonempty with h | h
  · rw [h,sum_empty]
  have bij := t.bijective u h
  have surj : (block D a u).image t.label = univ := by
    ext z
    obtain ⟨v,hv,e⟩ := bij.2.2 (show z ∈ (Set.univ : Set Z) from Set.mem_univ _)
    exact iff_of_true (mem_image.mpr ⟨v,hv,e⟩) (mem_univ _)
  let f (z : Z) := sel (t.target j u) (x (key u) z) - t.width j
  calc
    _ = ∑ v ∈ block D a u, f (t.label v) := by
      refine sum_congr rfl fun v hv => ?_
      have e := (mem_filter.mp hv).2
      have n := mem_compl.mp (mem_filter.mp hv).1
      unfold f
      rw [t.chosen,if_neg n,← e,t.key_root,t.same]
    _ = ∑ z ∈ (block D a u).image t.label, f z :=
      (sum_image (f := f) bij.2.1).symm
    _ = 0 := by
      rw [surj]
      simp only [f,sum_sub_distrib,Shuffle.sel_sum,t.exact_size,sum_const,card_univ,nsmul_eq_mul]
      ring

lemma center (j : J) (x : ∀ i, Trial I Z i) :
    Centered σ ((t.layer j).chosen x) D (t.layer j).width a := by
  intro f
  let b (v) := σ v * (sel ((t.layer j).chosen x) v - t.width j*(1-sel D v)) * f (a v)
  have eq : (∑ v ∈ Dᶜ, b v) = ∑ v, b v := by
    refine sum_subset (subset_univ _) ?_
    intro v _ no
    have hv : v ∈ D := not_not.mp (mt mem_compl.mpr no)
    simp only [b,t.chosen,hv,ite_true]
    simp [sel,hv]
  rw [← show (∑ v ∈ Dᶜ, b v) = ∑ v, σ v * (sel ((t.layer j).chosen x) v -
    (t.layer j).width*(1-sel D v)) * f (a v) from eq]
  rw [← sum_fiberwise_of_maps_to (g := a) (s := Dᶜ) (t := univ)
    (fun _ _ => mem_univ _) b]
  refine sum_eq_zero fun u _ => ?_
  calc
    _ = (σ u * (∑ v ∈ block D a u, (sel ((t.layer j).chosen x) v - t.width j)))*f u := by
      rw [Finset.mul_sum,Finset.sum_mul]
      refine sum_congr rfl fun v hv => ?_
      have e := (mem_filter.mp hv).2
      have n := mem_compl.mp (mem_filter.mp hv).1
      simp only [b,← e,t.sign_root,show sel D v = 0 by simp [sel,n],sub_zero,mul_one]
    _ = 0 := by rw [t.fixed,mul_zero,zero_mul]

theorem allocate : Allocation t.layer (chance I Z) P σ D a :=
  ⟨law_valid,t.marginal,t.balance,fun x j => t.center j x,t.bias,t.high⟩

end Deck
end VTHam.Layers.Triples
end
end

section
/-!
# Keeping the fixed insertion edges inside the preselected supports

In the A table the graph for the gate-packing distance must be fixed
before the gates are packed. Its receiver contributions depend only on
the samples and attachment supports, never on the later division of tips.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph
open VTHam.Layers VTHam.Layers.Sampling VTHam.Layers.Extension
open VT73 VT73.Orientation VT73.Ten.Layers
open scoped Classical

variable {V K E : Type} [Fintype V] [Fintype K] [Fintype E]
    {G : SimpleGraph V} {U D : Finset V} {O : Set V} {σ : V → ℝ}
    {J : K → SimpleGraph V} {m : K → ℕ} {d : V → ℤ}

def ReceiverData.supports (r : ReceiverData G σ U D O J m) :=
  graph r.z r.layer.sides ⊔ r.A

lemma ReceiverData.allowed (r : ReceiverData G σ U D O J m) : r.supports ≤ G :=
  sup_le (Sampling.Choice.graph_le r.smooth r.layer.sides r.z) r.legal

lemma ReceiverData.inside (r : ReceiverData G σ U D O J m) (a : E → V)
    (pay : Paid (signed σ d) J m) (count : copies a = d)
    (two : ∀ v, d v ≤ 2) (permitted : ∀ i, a i ∈ O) :
    ∃ F, Realized G (↑U : Set V) (copies a) F ∧ F ≤ r.supports := by
  let b : Empty → V := Empty.elim
  have same : copies (Sum.elim a b) = copies a := by
    rw [copies_sum]
    funext v
    simp [copies]
  have rows : ∀ i, Sum.elim a b i ∈ O := by
    rintro (i|i)
    · exact permitted i
    · exact i.elim
  have ok := Copies.matching (b := b) r.sample (pay.charged r.layer.sides.sign a count)
    (twice_of_bound _ (by rw [same,count]; exact two)) (fun i => i.elim) (by simp)
    r.opp r.nonneg (fun i => r.rows _ (rows i)) r.cert
  obtain ⟨F,h⟩ := realize (G := r.supports) (U := (↑U : Set V)) (a := Sum.elim a b)
    (fun i => Set.disjoint_right.mp r.apart (rows i))
    (fun _ _ e => Or.inl e) (fun _ _ e => Or.inr e) ok
  rw [same] at h
  exact ⟨F,⟨h.allowed.trans r.allowed,h.contact,h.degree⟩,h.allowed⟩

section Insertion

variable {I T P : Set V} {Q : SimpleGraph V} {U₀ D₀ : Finset V} {w : Stage V}

theorem insertion_inside (tables : Site (↑U : Set V) (↑D : Set V) I T P)
    (placement : Placement w I T) (cross : Cross σ (⨆ j, J j))
    (cover : ∀ i, w.graph i ≤ ⨆ j, J j) (q : Q ≤ ⨆ j, J j)
    (hq : valency Q = mass P)
    (first : ReceiverData G σ U U₀ (I ∪ T ∪ P) J (fun _ => 11))
    (second : ReceiverData G σ D D₀ (I ∪ T ∪ P) J (fun _ => 10)) :
    ∃ (A : Set V) (F H : SimpleGraph V), A ⊆ T ∧
      Realized G (↑U : Set V) (copies (withPairs I A P)) F ∧
      Realized G (↑D : Set V) (copies (channel I (T \ A))) H ∧
      F ≤ first.supports ∧ H ≤ second.supports := by
  obtain ⟨A,sub,h₁,h₂⟩ := placement.with_pairs cross cover q hq
  have size₁ (v : V) : load (mass I) A v + mass P v ≤ 2 := by
    by_cases hp : v ∈ P
    · have hn := Set.disjoint_left.mp tables.pairs hp
      have hi : v ∉ I := fun e => hn (.inl e)
      have ha : v ∉ A := fun e => hn (.inr (sub e))
      simp [load,mass,hp,hi,ha]
    · simp only [load,mass,hp,ite_false]
      split_ifs <;> omega
  have size₂ (v : V) : load (mass I) (T \ A) v ≤ 2 := by
    simp only [load,mass]
    split_ifs <;> omega
  have allowed₁ : ∀ i, withPairs I A P i ∈ I ∪ T ∪ P := by
    rintro ((x|x)|x)
    · exact .inl (.inl x.property)
    · exact .inl (.inr (sub x.property))
    · exact .inr x.property
  have allowed₂ : ∀ i, channel I (T \ A) i ∈ I ∪ T ∪ P := by
    rintro (x|x)
    · exact .inl (.inl x.property)
    · exact .inl (.inr x.property.1)
  obtain ⟨F,hF,lf⟩ := first.inside _ h₁ (copies_withPairs I A P) size₁ allowed₁
  obtain ⟨H,hH,lh⟩ := second.inside _ h₂ (copies_other I T A) size₂ allowed₂
  exact ⟨A,F,H,sub,hF,hH,lf,lh⟩

end Insertion

end VTHam.Join.Cancel
end
end

section
/-!
# A6. Cross supports and the fifty-fold expansion bound

The pair of shores is the whole source, including frozen points, and
the receiving layer. The same graph is used for all subsets of sources
and for any choices of one or two copies.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers

namespace VTHam.Layers.Cross
open Extension Sampling Incidence Triples

variable {V : Type} [Fintype V] {G T : SimpleGraph V} {X B U D S : Finset V}
    {P R : Weight V} {p b d μ τ k : ℝ}

def mask (dis : Disjoint X U) : SimpleGraph V where
  Adj v w := (v ∈ X ∧ w ∈ U) ∨ (w ∈ X ∧ v ∈ U)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;> exact disjoint_left.mp dis a b⟩

lemma region (dis : Disjoint (B ∪ D) U) :
    Region (mask dis) ((B ∪ D) ∪ U) B U D := by
  constructor
  · intro v hv
    simp only [mem_union] at hv ⊢
    tauto
  intro v w _ _ h
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · rcases mem_union.mp l with x|x
    · exact Or.inl ⟨x,r⟩
    exact Or.inr (Or.inr (Or.inl x))
  rcases mem_union.mp l with x|x
  · exact Or.inr (Or.inl ⟨x,r⟩)
  exact Or.inr (Or.inr (Or.inr x))

lemma mass_left (P : Weight V) (dis : Disjoint X U) {v : V} (h : v ∈ X) :
    Sampling.mass P (mask dis) (X ∪ U) v = P.mass v U := by
  have n := disjoint_left.mp dis h
  rw [Sampling.mass,Weight.mass,← sum_sel U]
  refine sum_congr rfl fun w _ => ?_
  by_cases y : w ∈ U <;> simp [Mask,mask,h,n,y,sel]

lemma mass_right (P : Weight V) (dis : Disjoint X U) {v : V} (h : v ∈ U) :
    Sampling.mass P (mask dis) (X ∪ U) v = P.mass v X := by
  have n := disjoint_left.mp dis.symm h
  rw [Sampling.mass,Weight.mass,← sum_sel X]
  refine sum_congr rfl fun w _ => ?_
  by_cases y : w ∈ X <;> simp [Mask,mask,h,n,y,sel]

lemma no_neighbors {S : Finset V} (inS : ∀ v w, T.Adj v w → v ∈ S)
    (v : V) (out : v ∉ S) : (T.neighborSet v).ncard = 0 := by
  have h : T.neighborSet v = ∅ := Set.eq_empty_of_forall_notMem fun w t => out (inS v w t)
  rw [h,Set.ncard_empty]

structure Bounds (T : SimpleGraph V) (X U : Finset V) (b p k : ℝ) : Prop where
  pos : 0 < k
  pp : 0 < p
  left : ∀ v ∈ X, 99/100*k ≤ ((T.neighborSet v).ncard:ℝ)
  right : ∀ v ∈ U, ((T.neighborSet v).ncard:ℝ) ≤ (b/p+3/1000)*k
  degree : ∀ v, ((T.neighborSet v).ncard:ℝ) ≤ 2*k
  across : ∀ v w, v ∈ X → T.Adj v w → w ∈ U

lemma degrees (dis : Disjoint (B ∪ D) U)
    (sample : Support G R P (mask dis) ((B ∪ D) ∪ U) τ p k T)
    (sm : Smoothing G R P d μ) (ts : τ ≤ 1)
    (pp : 0 < p) (le : b ≤ p)
    (rows : RowsOK P U p (p/1000)) (cols : RowsOK P B b (p/1000))
    (bad : ∀ v, P.mass v D ≤ p/1000)
    (tiny : quarter k * 162 ≤ 1/1000) :
    Bounds T (B ∪ D) U b p k := by
  have kp := sample.positive
  have qn := (quarter_pos kp).le
  have l (v : V) (hv : v ∈ B ∪ D) : |((T.neighborSet v).ncard:ℝ)/k-1| ≤ 2/1000 := by
    have a := sample.degree sm ts v
    rw [mass_left P dis hv] at a
    have h : |P.mass v U/p - 1| ≤ 1/1000 := by
      rw [div_sub_one pp.ne',abs_div,abs_of_pos pp,div_le_iff₀ pp]
      linarith only [rows v]
    have b : P.mass v U/p + 160 ≤ 162 := by linarith only [(abs_le.mp h).2]
    refine (abs_sub_le _ (P.mass v U/p) _).trans ?_
    linarith only [a,h,tiny,mul_le_mul_of_nonneg_left b qn]
  have ratio : b/p ≤ 1 := (div_le_one pp).mpr le
  have r (v : V) (hv : v ∈ U) : ((T.neighborSet v).ncard:ℝ)/k ≤ b/p+3/1000 := by
    have a := sample.degree sm ts v
    rw [mass_right P dis hv] at a
    have h : P.mass v (B ∪ D) / p ≤ b/p+2/1000 := by
      have ub : P.mass v (B ∪ D) ≤ P.mass v B + P.mass v D := by
        have h : P.mass v (B ∪ D) + P.mass v (B ∩ D) = P.mass v B + P.mass v D :=
          sum_union_inter
        linarith only [h,show 0 ≤ P.mass v (B ∩ D) from sum_nonneg fun w _ => P.nn v w]
      rw [div_le_iff₀ pp,add_mul,div_mul_cancel₀ _ pp.ne']
      linarith only [ub,(abs_le.mp (cols v)).2,bad v]
    have t : P.mass v (B ∪ D)/p + 160 ≤ 162 := by linarith only [ratio,h]
    linarith only [h,(abs_le.mp a).2,mul_le_mul_of_nonneg_left t qn,tiny]
  refine ⟨kp,pp,?_,fun v hv => (div_le_iff₀ kp).mp (r v hv),?_,?_⟩
  · intro v hv
    rw [← le_div_iff₀ kp]
    linarith only [(abs_le.mp (l v hv)).1]
  · intro v
    rw [← div_le_iff₀ kp]
    by_cases h : v ∈ (B ∪ D) ∪ U
    · rcases mem_union.mp h with a|a
      · linarith only [(abs_le.mp (l v a)).2]
      linarith only [r v a,ratio]
    rw [no_neighbors sample.inside _ h,Nat.cast_zero,zero_div]
    norm_num
  intro v w hv edge
  rcases sample.allowed edge with ⟨_,a⟩|⟨_,a⟩
  · exact a
  exact (disjoint_left.mp dis hv a).elim

def neighbors (T : SimpleGraph V) (S : Finset V) :=
  univ.filter fun w => ∃ v ∈ S, T.Adj v w

namespace Bounds

variable (h : Bounds T X U b p k)
include h

lemma licenses {v : V} (hv : v ∈ X) :
    1 ≤ ∑ w ∈ U, if T.Adj v w then 4/k else 0 := by
  have kp := h.pos
  have eq : ∑ w ∈ U, count T v w = ((T.neighborSet v).ncard:ℝ) := by
    rw [← Incidence.degree]
    refine sum_subset (subset_univ _) ?_
    intro w _ notin
    simp [count,show ¬ T.Adj v w from fun e => notin (h.across v w hv e)]
  calc
    _ ≤ 4/k*((T.neighborSet v).ncard:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ kp]
      linarith only [h.left _ hv,kp]
    _ = _ := by
      rw [← eq,Finset.mul_sum]
      exact sum_congr rfl fun w _ => by by_cases e : T.Adj v w <;> simp [count,e]

lemma expansion (ratio : p = 60*b) (sub : S ⊆ X) :
    50*S.card ≤ (neighbors T S).card := by
  let N := neighbors T S
  have l : (S.card:ℝ)*(99/100*k) ≤ ∑ v ∈ S, ∑ w ∈ N, count T v w := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun v hv => ?_
    refine (h.left _ (sub hv)).trans_eq ?_
    rw [← Incidence.degree]
    refine (sum_subset (subset_univ _) ?_).symm
    intro w _ no
    simp [count,show ¬ T.Adj v w from fun e => no (mem_filter.mpr ⟨mem_univ _,v,hv,e⟩)]
  have r : (∑ v ∈ S, ∑ w ∈ N, count T v w) ≤ (N.card:ℝ)*((b/p+3/1000)*k) := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨v,hv,adj⟩ := (mem_filter.mp hw).2
    have le := h.right w (h.across _ _ (sub hv) adj)
    rw [← Incidence.degree] at le
    refine le_trans ?_ le
    simp_rw [show ∀ v, count T v w = count T w v by intro v; unfold count; rw [T.adj_comm]]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by unfold count; split <;> norm_num)
  have val : b/p = 1/60 := (div_eq_iff h.pp.ne').mpr (by linarith only [ratio])
  rw [val] at r
  have trueLe : 50*(S.card:ℝ) ≤ (N.card:ℝ) := by
    apply le_of_mul_le_mul_right _ h.pos
    linarith only [l.trans r,mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) h.pos.le]
  exact_mod_cast trueLe

end Bounds
end VTHam.Layers.Cross
end
end

section
/-! # Replacing disjoint attachment paths by individual edges -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Columns Chvatal Chvatal.SwitchPath
open scoped Classical

variable {V J : Type*} {G K L : SimpleGraph V} {B Y E : Set V}

/-- The paths may be travelled in either direction. The Y ends will
be glued to an insertion. The E ends are on ordinary cycles. -/
structure Harness (K L : SimpleGraph V) (B Y E : Set V) : Prop where
  fixed : Segments K B (Y ∪ E)
  apart : Disjoint Y E
  degree : valency L = mass (Y ∪ E)
  path : ∀ ⦃x y⦄, L.Adj x y → K.Reachable x y
  crosses : ∀ ⦃x y⦄, L.Adj x y → (x ∈ Y ∧ y ∈ E) ∨ (x ∈ E ∧ y ∈ Y)

lemma Harness.flip (h : Harness K L B Y E) : Harness K L B E Y where
  fixed := by rw [Set.union_comm]; exact h.fixed
  apart := h.apart.symm
  degree := by rw [Set.union_comm]; exact h.degree
  path := h.path
  crosses _ _ e := (h.crosses e).symm

def chords (p : J → SwitchPath G) := ⨆ i, edge (p i).src (p i).dst

lemma route_sides {p : J → SwitchPath G} (dis : SwitchPath.Separated p) :
    Disjoint (sources p) (targets p) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨i,rfl⟩ ⟨j,hj⟩
  by_cases h : i = j
  · subst j
    exact (p i).ne hj.symm
  · exact Set.disjoint_left.mp (dis h) ((p i).ends_subset (.inl rfl))
      ((p j).ends_subset (.inr hj.symm))

lemma route_inside {p : J → SwitchPath G} :
    Disjoint (sources p ∪ targets p) (middle p) := by
  refine Set.disjoint_left.mpr ?_
  rintro x (⟨i,rfl⟩|⟨i,rfl⟩) h
  · exact h.2 ⟨i,.inl rfl⟩
  · exact h.2 ⟨i,.inr rfl⟩

lemma route_reaches {p : J → SwitchPath G}
    {x y : V} (e : (chords p).Adj x y) :
    (unionGraph p).Reachable x y ∧
    ((x ∈ sources p ∧ y ∈ targets p) ∨ (x ∈ targets p ∧ y ∈ sources p)) := by
  obtain ⟨i,ei⟩ := iSup_adj.mp e
  have path := (p i).reaches (le_unionGraph p i)
    ((p i).ends_subset (.inl rfl)) ((p i).ends_subset (.inr rfl))
  rcases ((edge_adj ..).mp ei).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨path,.inl ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩⟩
  · exact ⟨path.symm,.inr ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩⟩

variable [Fintype V]

lemma chords_degree {p : J → SwitchPath G} (dis : SwitchPath.Separated p) :
    valency (chords p) = mass (sources p ∪ targets p) := by
  have ends : sources p ∪ targets p = ⋃ i, (p i).ends := by
    ext v
    simp [sources,targets,SwitchPath.ends,eq_comm,exists_or]
  rw [ends]
  refine references_combine (fun i => edge (p i).src (p i).dst) _ ?_ ?_
  · intro i j h
    exact (dis h).mono (p i).ends_subset (p j).ends_subset
  · intro i
    funext x
    have h := Target.edge_degree (p i).ne x
    rw [← ncard_neighborSet] at h
    by_cases e : x = (p i).src ∨ x = (p i).dst <;>
      simp [valency,h,mass,SwitchPath.ends,e]

theorem harness {p : J → SwitchPath G} (dis : SwitchPath.Separated p) :
    Harness (unionGraph p) (chords p) (sources p ∪ targets p ∪ middle p)
      (sources p) (targets p) := by
  refine ⟨⟨⟨Set.subset_union_left,?_⟩,?_⟩,route_sides dis,chords_degree dis,
    fun _ _ e => (route_reaches e).1,fun _ _ e => (route_reaches e).2⟩
  · intro x
    rw [routes_degree p dis,mass_union route_inside,mass_union (route_sides dis)]
    unfold sources targets
    omega
  · rintro x (hx|hx)
    · exact ⟨x,hx,.rfl⟩
    obtain ⟨i,hi⟩ := hx.1
    exact ⟨_,.inl ⟨i,rfl⟩,(p i).reaches (le_unionGraph p i) hi
      ((p i).ends_subset (.inl rfl))⟩

end VTHam.Join.Cancel
end
end

section
/-!
Realize the complete fifteen-core structure using the registered
opposite-side references. The host for paying for all the paths is
the union of the supports of ReturnIndex, not the ambient graph.
-/

namespace VTHam.Widths
noncomputable section

open SimpleGraph Exits
open scoped Classical

variable {ℓ t : ℕ} {V : Type*} {G : SimpleGraph V} {p : Placement ℓ V}
  {J Γ : Request ℓ → SimpleGraph V}

/-- Only packing supports are used on the ordinary A cycles, and
both kinds of support occur on each of the two switch layers. -/
def returnSupport (hℓ : 0 < ℓ) (J Γ : Request ℓ → SimpleGraph V) (i : ReturnIndex ℓ) :=
  let r := returnRequest hℓ i
  match i with
  | .inl (_,true) => Γ r
  | .inr (.inr (.inr (.inr (.inr _)))) => Γ r
  | _ => J r

def returnHost (hℓ : 0 < ℓ) (J Γ : Request ℓ → SimpleGraph V) :=
  ⨆ i, returnSupport hℓ J Γ i

def allCores (p : Placement ℓ V) := ⋃ a : Fin 15, p.zone (core ℓ a)

lemma reserve_zone (p : Placement ℓ V) :
    p.zone (reserve ℓ) = p.zone (switches ℓ) ∪ allCores p := by
  rw [reserve, p.zone_union, p.zone_iUnion]
  rfl

lemma disjoint_zones (p : Placement ℓ V) : Disjoint (p.zone (switches ℓ)) (allCores p) := by
  exact Set.disjoint_iUnion_right.mpr fun a => p.separate (disjoint_switches_core ℓ a)

def coreRequest (hℓ : 0 < ℓ) (a : Fin 15) : Request ℓ :=
  returnRequest hℓ (.inr (.inr (.inl a)))

lemma core_layer (hℓ : 0 < ℓ) (p : Placement ℓ V) (a : Fin 15) :
    p.layer (coreRequest hℓ a) = p.zone (core ℓ a) := by
  rw [coreRequest, returnRequest, p.zone_diag]

lemma return_le (hℓ : 0 < ℓ) (Jinc : ∀ r, J r ≤ G) (Γinc : ∀ r, Γ r ≤ G) :
    returnHost hℓ J Γ ≤ G := by
  apply iSup_le
  rintro (⟨i,_|_⟩|p|p|p|p|p)
  all_goals first | exact Jinc _ | exact Γinc _

lemma mixed_in_return (hℓ : 0 < ℓ) (a : Fin 15) (i : Option (Fin 63)) (o : Bool) :
    J (acrossTree hℓ a i o) ≤ returnHost hℓ J Γ :=
  le_iSup (returnSupport hℓ J Γ) (.inr (.inr (.inr (.inl (a,i,o)))))

lemma core_in_return (hℓ : 0 < ℓ) (a : Fin 15) :
    J (coreRequest hℓ a) ≤ returnHost hℓ J Γ :=
  le_iSup (returnSupport hℓ J Γ) (.inr (.inr (.inl a)))

lemma switch_cross_in_return (hℓ : 0 < ℓ) (i : Fin 2) (o : Bool) :
    J (toSwitch hℓ i o) ≤ returnHost hℓ J Γ :=
  le_iSup (returnSupport hℓ J Γ) (.inr (.inr (.inr (.inr (.inl (i,o))))))

namespace References

variable [Finite V] (R : References p J)

include R

lemma tree_pairs (hℓ : 0 < ℓ) (Γ : Request ℓ → SimpleGraph V) (a : Fin 15) :
    Paired (returnHost hℓ J Γ) (p.zone (switches ℓ)) (p.zone (treeLayer ℓ a 0)) ∧
    ∀ i : Fin 63, Paired (returnHost hℓ J Γ)
      (p.zone (treeLayer ℓ a i.castSucc)) (p.zone (treeLayer ℓ a i.succ)) := by
  have e (i o) := (R.sub (acrossTree hℓ a i o)).trans
    (mixed_in_return (Γ := Γ) hℓ a i o)
  constructor
  · exact R.paired (by rw [card_switches]; unfold h; positivity)
      (by rw [card_switches,card_treeLayer]) (e none)
  · intro i
    exact R.paired (by rw [card_treeLayer]; unfold h; positivity)
      (by rw [card_treeLayer,card_treeLayer]) (e (some i))

lemma switch_pairs (hℓ : 0 < ℓ) (Γ : Request ℓ → SimpleGraph V) (i : Fin 2) :
    Paired (returnHost hℓ J Γ) (p.zone (allA ℓ)) (p.zone (switchLayer ℓ i)) :=
  R.paired (by rw [card_allA]; unfold h; positivity)
    (by rw [card_allA,card_switchLayer])
    (fun o => (R.sub (toSwitch hℓ i o)).trans (switch_cross_in_return hℓ i o))

lemma path_layers (hℓ : 0 < ℓ) (a : Fin 15) (Jinc : ∀ r, J r ≤ G)
    (Γinc : ∀ r, Γ r ≤ G) (S : TreeSupport G (p.zone (core ℓ a)) t)
    (sub : S.graph ≤ J (coreRequest hℓ a)) :
    ∃ L : PathLayers G (p.zone (switches ℓ)) (p.zone (core ℓ a)) t,
      ∀ X, L.rails X ⊔ L.support.graph ≤ returnHost hℓ J Γ := by
  have le := return_le hℓ Jinc Γinc
  obtain ⟨⟨e,he⟩,steps⟩ := R.tree_pairs hℓ Γ a
  choose f hf using steps
  have sep : Pairwise (fun i j => Disjoint (p.zone (treeLayer ℓ a i))
      (p.zone (treeLayer ℓ a j))) := by
    intro i j ne
    exact p.separate (Block.disjoint (fun h => ne (Block.tree.inj h).2))
  let L : PathLayers G (p.zone (switches ℓ)) (p.zone (core ℓ a)) t :=
    ⟨fun i => p.zone (treeLayer ℓ a i), p.zone_iUnion (treeLayer ℓ a), sep,
      p.separate (disjoint_switches_core ℓ a), e, fun x => le (he x),
      f, fun i x => le (hf i x), S⟩
  refine ⟨L, fun X => sup_le ?_ (sub.trans (core_in_return hℓ a))⟩
  exact L.rails_in X _ (fun z _ => he z) hf

theorem fifteen (hℓ : 0 < ℓ) (Jinc : ∀ r, J r ≤ G) (Γinc : ∀ r, Γ r ≤ G)
    (S : ∀ a, TreeSupport G (p.zone (core ℓ a)) t)
    (sub : ∀ a, (S a).graph ≤ J (coreRequest hℓ a)) :
    ∃ T : Fifteen G (p.zone (switches ℓ)) (allCores p) t,
      ∀ X, T.allowed X ≤ returnHost hℓ J Γ := by
  choose L hL using fun a => R.path_layers hℓ a Jinc Γinc (S a) (sub a)
  let T : Fifteen G (p.zone (switches ℓ)) (allCores p) t :=
    ⟨fun a => p.zone (core ℓ a), L, fun _ _ h => p.separate (disjoint_cores h),
      fun a => Set.subset_iUnion (fun i => p.zone (core ℓ i)) a, disjoint_zones p⟩
  exact ⟨T,fun X => iSup_le fun a => hL a X⟩

end References
end
end VTHam.Widths
end

section
/-!
# A7. Recovering small-set sparsity after rounding

Here δ is the inverse of the largest sampling factor and q⁴ = δ.
All pair counts are ordered. No assumption is made on the size of
the receiver beyond the availability of its three-step estimates.
-/

noncomputable section
open Finset Real
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers

namespace VTHam.Layers.Small
open Extension Triples

variable {V : Type} [Fintype V] {A : V → V → ℝ} {P R : Weight V}
  {S U : Finset V} {p δ q s M : ℝ} {y : V → ℝ}

def Thin (P : Weight V) (M δ : ℝ) :=
  ∀ Y : Finset V, (Y.card:ℝ) < M →
    (∑ v ∈ Y, P.mass v Y) ≤ δ^2*Y.card

lemma induced (P : Weight V) (Y : Finset V) :
    (∑ v ∈ Y, P.mass v Y) = prod P univ (sel Y) := by
  rw [← sum_sel Y,prod]
  refine sum_congr rfl fun v _ => ?_
  rw [Weight.mass,← sum_sel Y,Finset.mul_sum]
  exact sum_congr rfl fun w _ => by ring

lemma high (P : Weight V) (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1)
    (dn : 0 ≤ δ) : prod P univ y ≤
      (∑ v ∈ univ.filter (fun x => δ ≤ y x),
        P.mass v (univ.filter (fun x => δ ≤ y x))) + 2*δ*(∑ v, y v) := by
  let Y := univ.filter (fun x => δ ≤ y x)
  have err : 2*δ*(∑ v, y v) =
      ∑ v, ∑ w, P.w v w * (δ*y v + δ*y w) := by
    simp only [mul_add,sum_add_distrib]
    rw [sum_left P (fun v => δ*y v),sum_right P (fun v => δ*y v),← Finset.mul_sum]
    ring
  rw [induced,err,prod,prod,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have vv := (unit v).1
  have ww := (unit w).1
  have le : y v*y w ≤ sel Y v * sel Y w + (δ*y v + δ*y w) := by
    by_cases a : δ ≤ y v
    · by_cases b : δ ≤ y w
      · rw [show sel Y v = 1 by simp [Y,sel,a],show sel Y w = 1 by simp [Y,sel,b]]
        exact (mul_le_mul (unit v).2 (unit w).2 ww zero_le_one).trans
          (le_add_of_nonneg_right (by positivity))
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge b) vv,
        mul_nonneg dn ww,mul_nonneg (sel_nn Y v) (sel_nn Y w)]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge a) ww,
      mul_nonneg dn vv,mul_nonneg (sel_nn Y v) (sel_nn Y w)]
  change P.w v w * y v * y w ≤ P.w v w * sel Y v * sel Y w + _
  linarith only [mul_le_mul_of_nonneg_left le (P.nn v w)]

lemma global_prod (sparse : Thin P M δ) (mom : Moments U p s δ y)
    (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (pp : 0 < p) (dp : 0 < δ)
    (small : 2*s < M*δ*p) : p*prod P univ y ≤ 6*δ*s := by
  let Y := univ.filter (fun v => δ ≤ y v)
  have card : (Y.card:ℝ)*δ ≤ ∑ v, y v := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun v hv => (mem_filter.mp hv).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun v _ _ => (unit v).1))
  have size : (Y.card:ℝ) < M := by
    apply lt_of_mul_lt_mul_right _ dp.le
    apply lt_of_mul_lt_mul_right _ pp.le
    linarith only [mom.upper,small,mul_le_mul_of_nonneg_right card pp.le]
  have h : prod P univ y ≤ δ^2*Y.card + 2*δ*(∑ v, y v) :=
    (high P unit dp.le).trans (add_le_add (sparse Y size) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h pp.le,
    mul_le_mul_of_nonneg_left card (mul_pos pp dp).le,
    mul_le_mul_of_nonneg_left mom.upper dp.le]

lemma receiver_prod (sparse : Thin P M δ) (mom : Moments U p s δ y)
    (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (pp : 0 < p) (cap : p ≤ 1)
    (dp : 0 < δ) (ds : δ ≤ 1) (sn : 0 ≤ s)
    (small : 2*s < M*δ*p) (near : ∀ v, P.mass v U ≤ p*(1+δ))
    (test : p^2*(mixed P univ univ y - δ*s) ≤ mixed P U U y) :
    prod P U y ≤ 11*δ*p*s := by
  have bound := global_prod sparse mom unit pp dp small
  have lin : linear P U y ≤ p*(1+δ)*((1+δ)*s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mom.inner (by positivity))
    rw [Finset.mul_sum]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (near v) (unit v).1
  rw [quadratic,quadratic,whole_linear] at test
  linarith only [test,lin,mul_le_mul_of_nonneg_left bound pp.le,
    mul_le_mul_of_nonneg_left mom.lower pp.le,
    mul_le_mul_of_nonneg_left ds (mul_nonneg (mul_pos pp dp).le sn),
    mul_le_mul_of_nonneg_left cap (mul_nonneg (mul_pos pp dp).le sn),
    mul_nonneg (mul_pos pp dp).le sn]

lemma small_interior (P : Weight V) (sub : S ⊆ U)
    (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (pp : 0 < p)
    (qp : 0 < q) (qs : q ≤ 1)
    (heavy : prod P U y ≤ 11*q^4*p*S.card)
    (light : ∀ v, y v < q → P.mass v S ≤ 3*p*q) :
    (∑ v ∈ S, P.mass v S) ≤ 17*q*p*S.card := by
  let h (u v : V) := if y u < q then P.w u v else 0
  have er : (∑ v ∈ S, ∑ w ∈ S, h v w) ≤ (S.card:ℝ)*(3*p*q) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun v _ => ?_
    by_cases l : y v < q
    · simpa only [h,if_pos l,Weight.mass] using light v l
    simp only [h,if_neg l,sum_const_zero]
    positivity
  have rev : (∑ v ∈ S, ∑ w ∈ S, h w v) ≤ (S.card:ℝ)*(3*p*q) := by
    rw [sum_comm]; exact er
  have sn (v w) : 0 ≤ P.w v w * y v * y w :=
    mul_nonneg (mul_nonneg (P.nn v w) (unit v).1) (unit w).1
  have bound : prod P S y ≤ prod P U y := by
    refine le_trans (sum_le_sum fun v _ =>
      sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => sn v w)) ?_
    exact sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => sum_nonneg fun w _ => sn v w)
  have a : q^2*(∑ v ∈ S, P.mass v S) ≤ prod P S y +
      q^2*((∑ v ∈ S, ∑ w ∈ S, h v w) + ∑ v ∈ S, ∑ w ∈ S, h w v) := by
    simp only [prod,Weight.mass,mul_add,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    have p0 := P.nn v w
    have u0 : 0 ≤ h v w := by unfold h; split; exact p0; exact le_rfl
    have v0 : 0 ≤ h w v := by unfold h; split; exact P.nn _ _; exact le_rfl
    by_cases l : y v < q
    · have eq : h v w = P.w v w := if_pos l
      linarith only [sn v w,mul_nonneg (sq_nonneg q) v0,congrArg (fun t => q^2*t) eq]
    by_cases r : y w < q
    · have eq : h w v = P.w v w := (if_pos r).trans (P.symm _ _)
      linarith only [sn v w,mul_nonneg (sq_nonneg q) u0,congrArg (fun t => q^2*t) eq]
    have t := mul_le_mul_of_nonneg_left
      (mul_le_mul (le_of_not_gt l) (le_of_not_gt r) qp.le (unit v).1) p0
    linarith only [t,mul_nonneg (sq_nonneg q) u0,mul_nonneg (sq_nonneg q) v0]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos qp)
  linarith only [a,bound.trans heavy,mul_le_mul_of_nonneg_left (add_le_add er rev) (sq_nonneg q),
    mul_le_mul_of_nonneg_left qs (by positivity : 0 ≤ q^3*p*S.card)]

lemma screening {I : Type} {m : ℕ} {key : V → I} {color : I → Fin m}
    {W : Weight V} {μ : ℝ} (c : Coloring R key color)
    (mn : 0 ≤ μ) (ms : μ ≤ 1/2) (mix : P = Metric.mix R W mn ms)
    (S : Finset V) (v : V) :
    P.mass v S ≤ density (Data.screened R (fun y => color (key y))) S v +
      (2/(m:ℝ)+μ) := by
  let f (y) := if color (key y) = color (key v) then R.w v y else 0
  have fn (y) : 0 ≤ f y := by unfold f; split; exact R.nn _ _; exact le_rfl
  have a : (∑ y ∈ S, f y) ≤ 2/(m:ℝ) := by
    have le := c v (color (key v))
    rw [Fintype.card_fin] at le
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => fn x)).trans (le_trans (le_of_eq ?_) le)
    refine sum_congr rfl fun y _ => ?_
    by_cases e : color (key y) = color (key v) <;> simp [f,e]
  have w : ∑ y ∈ S, μ*W.w v y ≤ μ := by
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right mn ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun y _ _ => W.nn v y)).trans_eq (W.stochastic v))
  refine le_trans ?_ (add_le_add le_rfl (add_le_add a w))
  rw [density,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [mix]
  change (1-μ)*R.w v y + μ*W.w v y ≤ _
  by_cases e : color (key y) = color (key v) <;>
    simp only [Data.screened,f,e,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true] <;>
    linarith only [mul_nonneg mn (R.nn v y)]

lemma inside (sparse : Thin P M (q^4)) (cloud : Cloud U A p (q^4))
    (qp : 0 < q) (qs : q ≤ 1)
    (sub : S ⊆ U) (small : 2*(S.card:ℝ) < M*(q^4)*p)
    (unit : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (eq : y = fraction A U (sel S))
    (near : ∀ v, P.mass v U ≤ p*(1+q^4))
    (mask : ∀ v, P.mass v S ≤ density A S v + p*q)
    (test : p^2*(mixed P univ univ y - q^4*S.card) ≤ mixed P U U y) :
    (∑ v ∈ S, P.mass v S) ≤ 17*q*p*S.card := by
  have mom : Moments U p S.card (q^4) y := by rw [eq]; exact cloud.moments sub
  have pp := cloud.pos
  refine small_interior P sub unit pp qp qs
    (receiver_prod sparse mom unit pp cloud.cap (by positivity) cloud.ds
      (Nat.cast_nonneg _) small near test) ?_
  intro v h
  have raw : density A U v * y v = density A S v := by rw [eq]; exact cloud.raw sub v
  have b := mul_le_mul (cloud.max v) h.le (unit v).1 (by positivity)
  linarith only [raw,b,mask v]

end VTHam.Layers.Small
end
end

section
/-!
# A4. Uniform blocks after freezing exceptional vertices

Partition each shore into blocks using a tree on that shore. Discard the
block with the remainder and the blocks meeting frozen vertices.
-/
noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Ten.Returns

namespace VTHam.Layers.Tiling

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
  {A B C T F : Finset V} {Q U W : Finset (Finset V)}
  {P : Weight V} {D L : ℝ} {N h : ℕ}

lemma divide (graph : Backbone G H P D) (dn : 0 ≤ D)
    (s : shore G A) (np : 0 < N) (size : N ≤ A.card)
    (short : ((24*N:ℕ):ℝ) ≤ L^10) (budget : 64*(N:ℝ)*D^2 ≤ L^10) :
    ∃ Q T, Blocks G P A N L Q T :=
  graph.blocks dn s np size short budget

def live (U : Finset (Finset V)) := U.biUnion id

lemma present (v : V) : v ∈ live U ↔ ∃ B ∈ U, v ∈ B := mem_biUnion

structure Pack (G : SimpleGraph V) (P : Weight V) (N : ℕ)
    (L : ℝ) (U : Finset (Finset V)) : Prop where
  full : ∀ B ∈ U, B.card = N
  uniq : ∀ B ∈ U, ∀ C ∈ U, ∀ x ∈ B, x ∈ C → B = C
  close : ∀ B ∈ U, ∀ x y, x ∈ B → y ∈ B → Close G x y (24*N)
  cost : ∀ f, Binary f → ∀ z, Within U z →
    ∑ x ∈ live U, gap f x (z x) ≤ L * P.energy f


lemma Pack.size (r : Pack G P N L U) : (live U).card = U.card * N := by
  unfold live
  rw [card_biUnion]
  · rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun B b => r.full B b
  intro B b C c ne
  exact disjoint_left.mpr fun x y z => ne (r.uniq B b C c x y z)

lemma Pack.combine (r : Pack G P N L U) (s : Pack G P N L W)
    (dis : Disjoint (live U) (live W)) : Pack G P N (2*L) (U ∪ W) := by
  have bad : ∀ B ∈ U, ∀ C ∈ W, ∀ x ∈ B, x ∈ C → False :=
    fun B b C c x h j => disjoint_left.mp dis
      ((present x).mpr ⟨B,b,h⟩) ((present x).mpr ⟨C,c,j⟩)
  constructor
  · intro B b
    exact (mem_union.mp b).elim (r.full _) (s.full _)
  · intro B b C c x h j
    rcases mem_union.mp b with b|b <;> rcases mem_union.mp c with c|c
    · exact r.uniq B b C c x h j
    · exact (bad B b C c x h j).elim
    · exact (bad C c B b x j h).elim
    · exact s.uniq B b C c x h j
  · intro B b
    exact (mem_union.mp b).elim (r.close _) (s.close _)
  intro f bin z a
  have left := r.cost f bin z (fun B b => a B (mem_union_left _ b))
  have right := s.cost f bin z (fun B b => a B (mem_union_right _ b))
  rw [show live (U ∪ W) = live U ∪ live W by simp [live,union_biUnion],sum_union dis]
  linarith only [left,right]

lemma kept (r : Blocks G P A N L Q T) (sub : U ⊆ Q)
    (last : T ∉ U) : Pack G P N (L^10) U ∧ live U ⊆ A := by
  have clean : live U ⊆ A := by
    intro v hv
    obtain ⟨B,b,h⟩ := (present v).mp hv
    exact r.toTiles.sub (sub b) h
  refine ⟨⟨fun B b => r.full B (sub b) (fun e => last (e ▸ b)),
    fun B b C c => r.unique B (sub b) C (sub c),fun B b => r.near B (sub b),?_⟩,clean⟩
  intro f bin z hz
  let w (x : V) := if x ∈ live U then z x else x
  have c : Within Q w := by
    intro B b x h
    unfold w
    split
    · rename_i hx
      obtain ⟨C,a,k⟩ := (present _).mp hx
      rw [r.unique B b C (sub a) x h k]
      exact hz C a x k
    exact h
  calc
    _ = ∑ x ∈ live U, gap f x (w x) := sum_congr rfl fun x h => by simp [w,h]
    _ ≤ ∑ x ∈ A, gap f x (w x) :=
      sum_le_sum_of_subset_of_nonneg clean (fun x _ _ => gap_nn _ _ _)
    _ ≤ _ := r.cost _ bin _ c


lemma count (r : Tiles G A N Q T) (np : 0 < N) : Q.card = A.card / N :=
  r.number np

def seats (A F : Finset V) (N : ℕ) := A.card / N - (F.card+1)

lemma remainder (A F : Finset V) (np : 0 < N) :
    A.card ≤ seats A F N * N + (F.card + 2)*N := by
  have s : A.card / N ≤ seats A F N + (F.card+1) := by unfold seats; omega
  have t := Nat.mod_add_div A.card N
  have d := Nat.mod_lt A.card np
  have h := Nat.mul_le_mul_left N s
  nlinarith only [t,d,h]

lemma discard (r : Tiles G A N Q T) (F : Finset V) (np : 0 < N) :
    ∃ U ⊆ Q, T ∉ U ∧ Disjoint (live U) F ∧ U.card = seats A F N := by
  let gone := insert T (F.image r.cell)
  have few : gone.card ≤ F.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have enough : seats A F N ≤ (Q \ gone).card := by
    rw [seats,← count r np]
    exact (Nat.sub_le_sub_left few _).trans (le_card_sdiff _ _)
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq enough
  have incl : U ⊆ Q := fun B b => (mem_sdiff.mp (sub b)).1
  refine ⟨U,incl,fun u => (mem_sdiff.mp (sub u)).2 (mem_insert_self _ _),?_,sz⟩
  refine disjoint_left.mpr fun x h m => ?_
  obtain ⟨B,b,hx⟩ := (present _).mp h
  exact (mem_sdiff.mp (sub b)).2 (mem_insert_of_mem
    (mem_image.mpr ⟨x,m,r.cell_eq (incl b) hx⟩))

lemma prepare (graph : Backbone G H P D) (dn : 0 ≤ D)
    (s : shore G A) (np : 0 < N) (size : N ≤ A.card)
    (short : ((24*N:ℕ):ℝ) ≤ L^10) (budget : 64*(N:ℝ)*D^2 ≤ L^10)
    (F : Finset V) :
    ∃ U, Pack G P N (L^10) U ∧ live U ⊆ A ∧ Disjoint (live U) F ∧
      U.card = seats A F N := by
  obtain ⟨Q,T,r⟩ := divide graph dn s np size short budget
  obtain ⟨U,sub,last,dis,eq⟩ := discard r.toTiles F np
  exact ⟨U,(kept r sub last).1,(kept r sub last).2,dis,eq⟩

variable {e : G ≃g G}

lemma reversible (e : G ≃g G) (B : Finset V) : carry e.symm (carry e B) = B := by
  ext x
  simp only [in_carry]
  simp

lemma carry_inj (e : G ≃g G) : Function.Injective (carry e) := by
  intro B C h
  simpa only [reversible] using congrArg (carry e.symm) h

lemma carried_live (e : G ≃g G) :
    live (U.image (carry e)) = carry e (live U) := by
  ext x
  rw [present, in_carry, present]
  constructor
  · rintro ⟨C,hC,hx⟩
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hC
    exact ⟨B,hB,(in_carry e).mp hx⟩
  · rintro ⟨B,hB,hx⟩
    exact ⟨carry e B,mem_image_of_mem _ hB,(in_carry e).mpr hx⟩

/-- Only retained blocks are transported. For the cost, each choice on the
image induces a choice on the original family by conjugation. -/
lemma Pack.relabel (p : Pack G P N L U) (e : G ≃g G) (inv : Metric.Invariant G P) :
    Pack G P N L (U.image (carry e)) := by
  constructor
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    exact (carry_size e A).trans (p.full A hA)
  · intro B hB C hC x hx hy
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
    exact congrArg (carry e) (p.uniq A hA D hD _ ((in_carry e).mp hx) ((in_carry e).mp hy))
  · intro B hB x y hx hy
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    obtain ⟨w,short⟩ := p.close A hA a b ha hb
    exact ⟨w.map e.toHom,by simpa using short⟩
  · intro f bin z inside
    let back := fun x => e.symm (z (e x))
    have stays : Within U back := by
      intro B hB x hx
      exact (in_carry e).mp (inside (carry e B) (mem_image_of_mem _ hB) (e x)
        ((in_carry e).mpr (by simpa using hx)))
    have le := p.cost (fun x => f (e x)) (fun x => bin (e x)) back stays
    rw [inv.energy e f] at le
    rw [carried_live,carry,sum_map]
    simpa [back,gap] using le

structure Board (G : SimpleGraph V) (P : Weight V) (A F : Finset V)
    (N : ℕ) (L : ℝ) (U W : Finset (Finset V)) (e : G ≃g G) : Prop where
  pos : 0 < N
  shore_left : shore G A
  first : Pack G P N L U
  second : Pack G P N L W
  left : live U ⊆ A
  right : live W ⊆ Aᶜ
  good : Disjoint (live U) F
  still : Disjoint (live W) F
  count_left : U.card = seats A F N
  count_right : W.card = seats A F N
  equal : A.card = Aᶜ.card
  reflected : (∀ x, e x = x) ∨
    (carry e A = Aᶜ ∧ W = U.image (carry e) ∧ ∀ x, ¬ G.Adj x (e x))

theorem plain (graph : Backbone G H P D) (dn : 0 ≤ D)
    (s : shore G A) (supp : Metric.OnGraph G P)
    (np : 0 < N) (size : N ≤ A.card)
    (short : ((24*N:ℕ):ℝ) ≤ L^10) (budget : 64*(N:ℝ)*D^2 ≤ L^10)
    (F : Finset V) :
    ∃ U W, Board G P A F N (L^10) U W (RelIso.refl G.Adj) := by
  have eq := equal_shores s supp
  obtain ⟨U,l,a,g,u⟩ := prepare graph dn s np size short budget F
  obtain ⟨W,r,b,t,w⟩ := prepare graph dn (other_shore s) np (size.trans_eq eq) short budget F
  refine ⟨U,W,np,s,l,r,a,b,g,t,u,?_,eq,Or.inl (fun _ => rfl)⟩
  simpa only [seats,eq] using w

theorem mirror (graph : Backbone G H P D) (dn : 0 ≤ D)
    (s : shore G A) (inv : Metric.Invariant G P)
    (np : 0 < N) (size : N ≤ A.card)
    (short : ((24*N:ℕ):ℝ) ≤ L^10) (budget : 64*(N:ℝ)*D^2 ≤ L^10)
    (e : G ≃g G) (swap : carry e A = Aᶜ) (no : ∀ x, ¬ G.Adj x (e x))
    (F : Finset V) (stable : carry e F = F) :
    ∃ U, Board G P A F N (L^10) U (U.image (carry e)) e := by
  obtain ⟨U,l,a,dis,eq⟩ := prepare graph dn s np size short budget F
  have r' := l.relabel e inv
  have b : live (U.image (carry e)) ⊆ Aᶜ := by
    rw [carried_live, ← swap]
    exact fun _ h => (in_carry e).mpr (a ((in_carry e).mp h))
  have good : Disjoint (live (U.image (carry e))) F := by
    rw [carried_live]
    refine disjoint_left.mpr fun x m n => disjoint_left.mp dis ((in_carry e).mp m) ?_
    exact (in_carry e).mp (by rwa [stable])
  refine ⟨U,np,s,l,r',a,b,dis,good,eq,?_,?_,Or.inr ⟨swap,rfl,no⟩⟩
  · rwa [card_image_of_injective _ (carry_inj e)]
  exact (carry_size e A).symm.trans (congrArg Finset.card swap)

end VTHam.Layers.Tiling
end
end

section
/-!
The whole table as one instance of the shared permutation law.
The hypotheses concern only the underlying blocks of the permutation
sampling. In particular, there is no regularity or disjointness
hypothesis on labels for individual requests.
-/

namespace VTHam.Widths
noncomputable section

open scoped Classical
open Finset VT73 VTHam.Layers.Triples

variable {V I : Type} [Fintype V]
  {P : Weight V} {key : V → I} {a : V → V} {σ : V → ℝ} {D : Finset V}
  {ℓ b k : ℕ}

structure ShuffleBlocks (P : Weight V) (ℓ b k : ℕ) (key : V → I)
    (a : V → V) (σ : V → ℝ) (D : Finset V) where
  length : 0 < ℓ
  copies : 0 < b
  many : 1025 ≤ k
  side : V → Bool
  mark : Bool → Fin b
  label : V → Label ℓ b k
  balance : ∑ v ∈ D, σ v = 0
  key_root : ∀ v, key (a v) = key v
  sign_root : ∀ v, σ (a v) = σ v
  side_root : ∀ v, side (a v) = side v
  bijective : ∀ u, (block D a u).Nonempty →
    Set.BijOn label (↑(block D a u) : Set V) Set.univ
  separate : ∀ v w, 0 < P.w v w → v ∉ D → w ∉ D → key v = key w →
    label v ≠ label w ∧ mark (side v) ≠ mark (side w)

namespace ShuffleBlocks

variable (s : ShuffleBlocks P ℓ b k key a σ D)

def deck : Deck P (Request ℓ) (Label ℓ b k) key a σ D where
  label := s.label
  target := fun j v => target k j (s.side v) (s.mark (s.side v))
  width := fun j => j.mass b
  pos := fun j => j.pos s.length s.copies
  cap := fun j => j.cap s.length s.copies
  exact_size := fun j v => target_exact s.length s.copies _ _ _
  large := label_large s.length s.copies s.many
  balance := s.balance
  key_root := s.key_root
  sign_root := s.sign_root
  same := by intro j v; rw [s.side_root]
  bijective := s.bijective
  distinct := by
    intro v w e hv hw he
    obtain ⟨h₁,h₂⟩ := s.separate v w e hv hw he
    exact ⟨h₁, fun _ _ => target_separated h₂ _ _ _ _⟩

variable (x : ∀ i, Deck.Trial I (Label ℓ b k) i)

def value (v : V) := x (key v) (s.label v)

def placement : Placement ℓ V where
  side := s.side
  slot := fun v => (s.value x v).2.1
  live := fun v => v ∉ D ∧ (s.value x v).1 = s.mark (s.side v)

lemma chosen (r : Request ℓ) :
    (↑((s.deck.layer r).chosen x) : Set V) = (s.placement x).layer r := by
  ext v
  change v ∈ s.deck.set r x ↔ _
  simp only [Deck.set, mem_filter, mem_univ, true_and, deck, mem_target,
    Placement.mem_layer, placement, value, and_assoc]

lemma actual_mass (r : Request ℓ) :
    (s.deck.layer r).width = r.mass b := rfl

lemma chosen_cross (u : Cross ℓ) :
    Disjoint ((s.deck.layer u.val.1).chosen x) ((s.deck.layer u.val.2).chosen x) := by
  rw [← Finset.disjoint_coe, s.chosen, s.chosen]
  exact (s.placement x).apart u.property.1

lemma step_twice (family : Bool) (J : Finset (Step ℓ)) (v : V) :
    (J.filter (fun j => v ∈ (s.deck.layer (step s.length family j)).chosen x)).card ≤ 2 := by
  have he (j : Step ℓ) :
      v ∈ (s.deck.layer (step s.length family j)).chosen x ↔
        v ∈ (s.placement x).layer (step s.length family j) := by
    rw [← s.chosen, Finset.mem_coe]
  simp_rw [he]
  exact (s.placement x).counted_twice _ _ _ _

lemma value_bijective (u : V) (hu : (block D a u).Nonempty) :
    Set.BijOn (s.value x) (↑(block D a u) : Set V) Set.univ := by
  have he : Set.EqOn (s.value x) (x (key u) ∘ s.label) (↑(block D a u) : Set V) := by
    intro v hv
    have hv' := (mem_filter.mp hv).2
    have he := (congrArg key hv').symm.trans (s.key_root v)
    rw [value, Function.comp_apply, he]
  have hx : Set.BijOn (x (key u)) Set.univ Set.univ :=
    Equiv.bijective _ |>.bijOn_univ
  exact (hx.comp (s.bijective u hu)).congr he.symm

/-- Every nonempty block gives exactly k vertices of each slot.
The block is on one side. -/
lemma cell_count (u : V) (hu : (block D a u).Nonempty) (i : Slot ℓ) :
    ((block D a u).filter (fun v => v ∈ (s.placement x).zone {i})).card = k := by
  let p := s.mark (s.side u)
  have he (v : V) (hv : v ∈ block D a u) :
      v ∈ (s.placement x).zone {i} ↔ s.value x v ∈ cell k p i := by
    have ha := (mem_filter.mp hv).2
    have hd := mem_compl.mp (mem_filter.mp hv).1
    simp only [Placement.mem_zone, placement, mem_cell, mem_singleton, p, ← ha, s.side_root,
      hd, not_false_eq_true, true_and]
  obtain ⟨-,inj,sur⟩ := s.value_bijective x u hu
  refine Eq.trans ?_ (card_cell (k := k) p i)
  apply Finset.card_bij (fun v _ => s.value x v)
  · intro v hv
    exact (he v (mem_filter.mp hv).1).mp (mem_filter.mp hv).2
  · intro v hv w hw eq
    exact inj (mem_filter.mp hv).1 (mem_filter.mp hw).1 eq
  · intro l hl
    obtain ⟨v,hv,rfl⟩ := sur (Set.mem_univ l)
    exact ⟨v,mem_filter.mpr ⟨hv,(he v hv).mpr hl⟩,rfl⟩

end ShuffleBlocks

end

end VTHam.Widths
end

section
/-!
# The two rows of incidences from the actual path packings

The covered part of an ordinary row splits into tips of the attachments
and free points. The part of a gate row assigned to B consists exactly
of the extensions (outside their starts) and the unused points.
-/

noncomputable section

namespace VTHam.Join.Cancel.Rows

open Set SimpleGraph Columns Chvatal Exits
open scoped Classical

variable {V : Type*} {G K A Γ Δ J L : SimpleGraph V} {X Z W : Set V} {n m : ℕ}
    {P : CyclePacking Γ J Z n} {Q : CyclePacking Δ L W m}

lemma match_degree {M : SimpleGraph V} {T : Set V} (h : MatchingOn M T) :
    valency M = mass T := by
  funext v
  simp [valency,h v,mass]

lemma source (p : Spokes G X) : sources p.path = X := by
  ext v
  exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun hx => ⟨⟨v,hx⟩,rfl⟩⟩

lemma inside (p : Spokes G X) : middle p.path = p.interior := by
  ext x
  exact and_congr_right fun _ => not_congr (p.ends x).symm

lemma used (p : Spokes G X) : X ∪ p.tips ∪ p.interior = p.used := by
  ext x
  exact ⟨fun h => h.elim (fun e => p.ends_used e) And.left,fun h =>
    (em (x ∈ X ∪ p.tips)).imp id (fun e => ⟨h,e⟩)⟩

lemma covered (o : Ordinary G K X P) : o.path.tips ∪ o.free = P.covered := by
  ext x
  exact ⟨fun h => h.elim (fun e => o.reaches e) And.left,fun h =>
    (em (x ∈ o.path.tips)).imp id (fun e => ⟨h,e⟩)⟩

lemma piece (o : Ordinary G K X P) :
    Parts Z (middle o.path.path) (targets o.path.path) o.free := by
  rw [inside]
  change Parts Z o.path.interior o.path.tips o.free
  refine ⟨?_,?_,?_,?_⟩
  · rintro x ((h|h)|h)
    · exact (o.internal h).1
    · exact P.cover (o.reaches h)
    · exact o.free_subset h
  · exact Set.disjoint_left.mpr fun _ h t => h.2 (.inr t)
  · exact Set.disjoint_left.mpr fun _ h f => (o.internal h).2 f.1
  · exact Set.disjoint_left.mpr fun _ t f => f.2 t

lemma spare_ordinary (o : Ordinary G K X P) : spare o.path.path Z o.free = o.unused := by
  unfold spare unused
  rw [inside]
  change Z \ (o.path.interior ∪ o.path.tips ∪ o.free) = _
  rw [Set.union_assoc,covered]
  ext x
  simp only [Ordinary.unused,CyclePacking.uncovered,Set.mem_union,Set.mem_sdiff]
  tauto

lemma remaining (o : Ordinary G K X P) :
    o.free ∪ o.unused = Z \ o.path.used := by
  ext x
  have out : x ∈ Z → x ∉ X := fun hx => Set.disjoint_right.mp o.outside hx
  have inZ : x ∈ P.covered → x ∈ Z := fun hx => P.cover hx
  have tc : x ∈ o.path.tips → x ∈ P.covered := fun hx => o.reaches hx
  have ic : x ∈ o.path.interior → x ∉ P.covered := fun hx => (o.internal hx).2
  rw [← used o.path]
  simp only [Ordinary.free,Ordinary.unused,CyclePacking.uncovered,Set.mem_sdiff,Set.mem_union]
  tauto

variable [Fintype V]

lemma physical (p : Spokes G X) : Harness p.graph p.compressed p.used X p.tips := by
  have eq : chords p.path = p.compressed := by
    ext x y
    constructor
    · intro e
      obtain ⟨i,hi⟩ := iSup_adj.mp e
      exact ⟨i,((edge_adj ..).mp hi).1⟩
    · rintro ⟨i,e⟩
      refine iSup_adj.mpr ⟨i,(edge_adj ..).mpr ⟨e,?_⟩⟩
      rintro rfl
      exact (p.jump i).ne (by rcases e with h|h; exact h.1.symm.trans h.2; exact h.2.symm.trans h.1)
  have f := harness p.apart
  rw [eq,source,inside] at f
  change Harness p.graph p.compressed (X ∪ p.tips ∪ p.interior) X p.tips at f
  rwa [used] at f

lemma gate_piece (q : Gate G A X Q) :
    Parts W (middle q.path.path) (targets q.path.path) q.aPoints := by
  rw [inside]
  change Parts W q.path.interior q.path.tips q.aPoints
  refine ⟨?_,?_,?_,?_⟩
  · rintro x ((h|h)|h)
    · rcases q.interior h with e|e
      · exact e.1
      · exact Q.cover (q.b_covered (.inl e))
    · exact Q.cover (q.b_covered (.inr h))
    · exact Q.cover h.1
  · exact Set.disjoint_left.mpr fun _ h t => h.2 (.inr t)
  · exact Set.disjoint_left.mpr fun _ h f => Set.disjoint_left.mp q.a_unused f h.1
  · exact Set.disjoint_left.mpr fun _ t f => f.2 (.inr t)

omit [Fintype V] in
lemma spare_gate (q : Gate G A X Q) : spare q.path.path W q.aPoints = q.unused := by
  ext x
  unfold spare unused
  rw [inside]
  change x ∈ W \ (q.path.interior ∪ q.path.tips ∪ q.aPoints) ↔ _
  have out : x ∈ W → x ∉ X := fun h => Set.disjoint_right.mp q.outside h
  have part : x ∈ Q.covered → x ∈ q.aPoints ∨ x ∈ q.path.used := by
    intro hc
    by_cases h : x ∈ q.bPoints
    · exact .inr (q.b_used h)
    · exact .inl ⟨hc,h⟩
  have sub : x ∈ q.aPoints → x ∈ Q.covered := fun h => h.1
  rw [Gate.unused,← used q.path]
  simp only [Set.mem_sdiff,Set.mem_union,CyclePacking.uncovered]
  rw [← used q.path] at part
  simp only [Set.mem_union] at part
  tauto

lemma gate_remainder (q : Gate G A X Q) :
    q.path.used ∪ q.unused = X ∪ (W \ q.aPoints) := by
  ext x
  constructor
  · rintro (h|h)
    · rcases q.used_subset h with e|e|e
      · exact .inl e
      · exact .inr ⟨e.1,Set.disjoint_right.mp q.a_unused h⟩
      · exact .inr ⟨Q.cover (q.b_covered e),Set.disjoint_right.mp q.a_unused h⟩
    · exact .inr ⟨h.1.1,fun a => h.1.2 a.1⟩
  · rintro (h|⟨h,hn⟩)
    · exact .inl (q.path.ends_used (.inl h))
    · by_cases hu : x ∈ q.path.used
      · exact .inl hu
      · exact .inr ⟨⟨h,fun e => hn ⟨e,fun b => hu (q.b_used b)⟩⟩,hu⟩

end VTHam.Join.Cancel.Rows
end
end

section
/-!
# Appending the paths at one side of a fixed group

When the terminals Y are the free tips in B, the paths are traversed
backwards along the extensions. At the final step Y is the last column
and the paths are the attachments. In each case exactly one path is
appended to a terminal, and no two ports are joined by an attachment.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns
open scoped Classical

variable {V : Type*} {K Z N R : SimpleGraph V} {r : V → ℕ} {c : ℕ}
    {B T W Y E : Set V} {x y : V}

namespace Harness

lemma other (b : Harness Z N W Y E) (h : x ∈ Y) : otherEnd N x ∈ E :=
  ((b.crosses (otherEnd_adj b.degree (Or.inl h))).resolve_right
    (fun e => Set.disjoint_left.mp b.apart h e.1)).2

lemma previous (b : Harness Z N W Y E) (h : x ∈ E) : otherEnd N x ∈ Y :=
  b.flip.other h

lemma escape (b : Harness Z N W Y E) (h : x ∈ Y) :
    Z.Reachable x (otherEnd N x) := b.path (otherEnd_adj b.degree (.inl h))

end Harness

namespace Panel

variable [Fintype V]

lemma extended (a : Panel r c ⊥ K K B T Y) (b : Harness Z N W Y E)
    (meet : B ∩ W = Y) (hit : ∀ ⦃x y⦄, K.Adj x y → x ∈ T ∨ y ∈ T) :
    Segments (K ⊔ Z) (B ∪ W) (T ∪ E) ∧ Disjoint T W ∧
      ∀ x, valency (K ⊔ N) x + mass (T ∪ E) x ≤ 2 * mass (B ∪ W) x := by
  have off : Disjoint T W := by
    refine Set.disjoint_left.mpr fun x hx hw => Set.disjoint_left.mp a.apart hx ?_
    rw [← meet]
    exact ⟨a.fixed.ends (.inl hx),hw⟩
  have no : Disjoint K Z := by
    refine SimpleGraph.disjoint_left.mpr ?_
    intro x y e f
    exact (hit e).elim (fun h => Set.disjoint_left.mp off h (b.fixed.adj f))
      (fun h => Set.disjoint_left.mp off h (b.fixed.adj f.symm))
  have eq : B ∩ W = (T ∪ Y) ∩ (Y ∪ E) := by
    rw [meet]
    refine Set.Subset.antisymm (fun _ h => ⟨.inr h,.inl h⟩) ?_
    exact fun _ h => h.1.resolve_left (fun hx => Set.disjoint_left.mp off hx (b.fixed.ends h.2))
  have ends : (T ∪ Y) \ (Y ∪ E) ∪ ((Y ∪ E) \ (T ∪ Y)) = T ∪ E := by
    ext x
    have ty : x ∈ T → x ∉ Y := fun ht => Set.disjoint_left.mp a.apart ht
    have te : x ∈ T → x ∉ E := fun ht he => Set.disjoint_left.mp off ht (b.fixed.ends (.inr he))
    have ye : x ∈ Y → x ∉ E := fun hy => Set.disjoint_left.mp b.apart hy
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have d := a.fixed.toDegrees.glue b.fixed.toDegrees eq no
  rw [ends] at d
  refine ⟨⟨d,?_⟩,off,?_⟩
  · have follow {x z} (hz : z ∈ Y) (pz : (K ⊔ Z).Reachable x z) :
        ∃ w ∈ T ∪ E, (K ⊔ Z).Reachable x w :=
      ⟨_,.inr (b.other hz),pz.trans ((b.escape hz).mono le_sup_right)⟩
    rintro x (hx|hx)
    · obtain ⟨z,hz,pz⟩ := a.fixed.reaches x hx
      rcases hz with h|h
      · exact ⟨_,.inl h,pz.mono le_sup_left⟩
      · exact follow h (pz.mono le_sup_left)
    · obtain ⟨z,hz,pz⟩ := b.fixed.reaches x hx
      rcases hz with h|h
      · exact follow h (pz.mono le_sup_right)
      · exact ⟨_,.inr h,pz.mono le_sup_right⟩
  · intro x
    have le : valency N x ≤ valency Z x := by
      rw [b.degree]
      by_cases hx : x ∈ Y ∪ E
      · simp [mass,hx,valency,b.fixed.at_end hx]
      · simp [mass,hx,valency]
    rw [← d.degree x,valency_sup no]
    have := valency_sup_le K N x
    omega

/-- The swap at the ends of the appended paths fixes the physical
ports. Conjugating the old pairing by this swap gives the new pairing. -/
def extend (a : Panel r c ⊥ K K B T Y) (b : Harness Z N W Y E)
    (meet : B ∩ W = Y) (hit : ∀ ⦃x y⦄, K.Adj x y → x ∈ T ∨ y ∈ T)
    (touch : ∀ x ∈ Y, K.Adj x (a.mate x))
    (ordinary : ∀ ⦃x y⦄, x ∈ E → ¬R.Adj x y) :
    Panel r c R (K ⊔ Z) (K ⊔ N) (B ∪ W) T E := by
  obtain ⟨seg,off,size⟩ := a.extended b meet hit
  let s := otherEnd N
  have inv : Function.Involutive s := otherEnd_back b.degree
  have still {x} (hx : x ∈ T) : s x = x :=
    otherEnd_fixed b.degree (fun h => Set.disjoint_left.mp off hx (b.fixed.ends h))
  have before {x} (hx : x ∈ T ∪ E) : s x ∈ T ∪ Y := by
    rcases hx with h|h
    · rw [still h]; exact .inl h
    · exact .inr (b.previous h)
  have after {x} (hx : x ∈ T ∪ Y) : s x ∈ T ∪ E := by
    rcases hx with h|h
    · rw [still h]; exact .inl h
    · exact .inr (b.other h)
  have go {x} (h : x ∈ T ∪ E) : Z.Reachable x (s x) := by
    rcases h with h|h
    · rw [still h]
    · exact b.path (otherEnd_adj b.degree (.inr h))
  refine ⟨seg,off.mono_right (fun _ h => b.fixed.ends (.inr h)),size,
    fun x => s (a.mate (s x)),fun h => after (a.stays (before h)),?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [inv,a.back (before hx),inv]
  · intro x hx he
    apply a.ne (before hx)
    have e := congrArg s he
    rwa [inv] at e
  · intro x hx
    have hm : a.mate (s x) ∈ T := a.terminal (b.previous hx)
    rw [still hm]
    exact hm
  · intro x hx
    have p := (go hx).mono (show Z ≤ K ⊔ Z from le_sup_right)
    have q := (a.path (before hx)).mono (show K ≤ K ⊔ Z from le_sup_left)
    have t := go (after (a.stays (before hx)))
    rw [inv] at t
    exact (p.trans q).trans (t.symm.mono le_sup_right)
  · intro x hx
    rcases hx with h|h
    · rw [still h]
      rcases a.stays (.inl h) with hm|hm
      · rw [still hm]
        exact hop_mono (a.short (.inl h)) le_sup_left
      · have e := touch _ hm
        rw [a.back (.inl h)] at e
        exact ⟨.cons (.inl e.symm) (.cons (.inr (otherEnd_adj b.degree (.inl hm))) .nil),by simp⟩
    · have hy : s x ∈ Y := b.previous h
      rw [still (a.terminal hy)]
      exact ⟨.cons (.inr (otherEnd_adj b.degree (.inr h))) (.cons (.inl (touch _ hy)) .nil),by simp⟩
  · intro x hx hm
    rw [still hx] at hm ⊢
    have h := still hm
    rw [inv] at h
    rw [← h]
    exact a.rise hx (h.symm ▸ hm)
  · exact fun hx e => (ordinary hx e).elim

end Panel

end VTHam.Join.Cancel
end
end

section
/-!
Reference edges on the reserve and the three other sources of
charges used by the root and exit paths. All use the same finite
ReturnIndex requests as the numerical bound in Costs.
-/

namespace VTHam.Widths

noncomputable section
open SimpleGraph Exits
open scoped Classical

variable {ℓ : ℕ} {V : Type*} {p : Placement ℓ V} {J Γ : Request ℓ → SimpleGraph V}

abbrev ReserveBlock := Fin 2 ⊕ (Fin 15 × Fin 64)

def reserveBlock (ℓ : ℕ) : ReserveBlock → Block ℓ
  | .inl t => .switches t
  | .inr (a,i) => .tree a i

def reserveBill (ℓ : ℕ) : ReserveBlock → ReturnIndex ℓ
  | .inl t => .inl (t,false)
  | .inr x => .inr (.inl x)

def switchRequest (hℓ : 0 < ℓ) (i : Fin 2) : Request ℓ :=
  returnRequest hℓ (.inl (i,true))

def cutRequest (hℓ : 0 < ℓ) (i : Fin ℓ) : Request ℓ :=
  returnRequest hℓ (.inr (.inr (.inr (.inr (.inr i)))))

lemma reserveBlock_inj (ℓ : ℕ) : Function.Injective (reserveBlock ℓ) := by
  rintro (a|⟨i,t⟩) (b|⟨j,u⟩) e
  all_goals simp only [reserveBlock] at e
  · rw [Block.switches.inj e]
  · cases e
  · cases e
  · obtain ⟨rfl,rfl⟩ := Block.tree.inj e
    rfl

lemma reserve_sites (p : Placement ℓ V) :
    (⋃ i, p.zone (reserveBlock ℓ i).cells) = p.zone (switches ℓ) ∪ allCores p := by
  rw [← reserve_zone]
  ext v
  rw [Set.mem_iUnion, Placement.mem_zone, mem_reserve]
  constructor
  · rintro ⟨i|⟨a,i⟩,hv,hi⟩
    · exact ⟨hv, .inl ⟨i, Block.mem_cells.mp hi⟩⟩
    · exact ⟨hv, .inr ⟨a,i, Block.mem_cells.mp hi⟩⟩
  · rintro ⟨hv, ⟨i,hi⟩ | ⟨a,i,hi⟩⟩
    · exact ⟨.inl i,hv,Block.mem_cells.mpr hi⟩
    · exact ⟨.inr (a,i),hv,Block.mem_cells.mpr hi⟩

lemma billed_layer (hℓ : 0 < ℓ) (p : Placement ℓ V) (i : ReserveBlock) :
    p.layer (returnRequest hℓ (reserveBill ℓ i)) = p.zone (reserveBlock ℓ i).cells := by
  rcases i with t|⟨a,j⟩ <;> rw [reserveBill,returnRequest,p.zone_diag] <;> rfl

lemma reserve_in_host (hℓ : 0 < ℓ) (i : ReserveBlock) :
    J (returnRequest hℓ (reserveBill ℓ i)) ≤ returnHost hℓ J Γ := by
  rcases i with t|⟨a,j⟩
  · exact le_iSup (returnSupport hℓ J Γ) (.inl (t,false))
  · exact le_iSup (returnSupport hℓ J Γ) (.inr (.inl (a,j)))

lemma switch_site (hℓ : 0 < ℓ) (p : Placement ℓ V) (i : Fin 2) :
    p.layer (switchRequest hℓ i) = p.zone (switchLayer ℓ i) := by
  rw [switchRequest,returnRequest,p.zone_diag]

lemma cut_site (hℓ : 0 < ℓ) (p : Placement ℓ V) (i : Fin ℓ) :
    p.layer (cutRequest hℓ i) = p.zone (ordinary (.inl i)) := by
  rw [cutRequest,returnRequest,p.zone_diag]

def switchHost (hℓ : 0 < ℓ) (Γ : Request ℓ → SimpleGraph V) :=
  ⨆ i, Γ (switchRequest hℓ i)

def cutHost (hℓ : 0 < ℓ) (Γ : Request ℓ → SimpleGraph V) :=
  ⨆ i, Γ (cutRequest hℓ i)

def crossHost (hℓ : 0 < ℓ) (J : Request ℓ → SimpleGraph V) :=
  ⨆ i, ⨆ o, J (toSwitch hℓ i o)

lemma switch_le (hℓ : 0 < ℓ) : switchHost hℓ Γ ≤ returnHost hℓ J Γ :=
  iSup_le fun i => le_iSup (returnSupport hℓ J Γ) (.inl (i,true))

lemma cut_le (hℓ : 0 < ℓ) : cutHost hℓ Γ ≤ returnHost hℓ J Γ :=
  iSup_le fun i => le_iSup (returnSupport hℓ J Γ) (.inr (.inr (.inr (.inr (.inr i)))))

lemma cross_le (hℓ : 0 < ℓ) : crossHost hℓ J ≤ returnHost hℓ J Γ :=
  iSup_le fun i => iSup_le fun o => switch_cross_in_return hℓ i o

namespace References

variable (R : References p J)

def red (hℓ : 0 < ℓ) : SimpleGraph V :=
  ⨆ i, R.matchGraph (returnRequest hℓ (reserveBill ℓ i))

lemma red_le (hℓ : 0 < ℓ) : R.red hℓ ≤ returnHost hℓ J Γ :=
  iSup_le fun i => (R.sub _).trans (reserve_in_host hℓ i)

lemma red_degree [Fintype V] (hℓ : 0 < ℓ) :
    Join.Cancel.valency (R.red hℓ) = Join.Cancel.mass (p.zone (switches ℓ) ∪ allCores p) := by
  rw [← reserve_sites]
  refine Join.Cancel.references_combine (fun i =>
    R.matchGraph (returnRequest hℓ (reserveBill ℓ i))) (fun i => p.zone (reserveBlock ℓ i).cells)
    (fun _ _ h => p.separate (Block.disjoint ((reserveBlock_inj ℓ).ne h))) ?_
  intro i
  rw [R.degree, billed_layer]

include R in
lemma access_pair [Finite V] (hℓ : 0 < ℓ) (i : Fin 2) :
    Paired (crossHost hℓ J) (p.zone (allA ℓ)) (p.zone (switchLayer ℓ i)) := by
  apply R.paired (by rw [card_allA]; unfold h; positivity) (by rw [card_allA,card_switchLayer])
  intro o
  exact (R.sub (toSwitch hℓ i o)).trans (le_iSup_of_le i (le_iSup_of_le o le_rfl))

end References
end
end VTHam.Widths
end

section
/-!
# A4. The minimum size parameter in the ambient bipartite graph

We can require minimum degree from the start, at the cost of one factor
two in the estimate for smaller sets. The degree and thinning arguments
will use the same deletion lemma.
-/
noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation

namespace VTHam.Layers.Dense
open Incidence

variable {V : Type} [Fintype V] {G J H : SimpleGraph V} {S A B U : Finset V}
  {P R W : Weight V} {ε q μ δ : ℝ} {d M : ℕ} {v w : V}

def Core (G : SimpleGraph V) (S : Finset V) (q : ℝ) :=
  S.Nonempty ∧ ∀ v ∈ S, q ≤ ∑ w ∈ S, Incidence.count G v w

lemma degree_on (G : SimpleGraph V) (v : V) (S : Finset V) :
    (∑ w ∈ S, Incidence.count G v w) = ((S.filter (G.Adj v)).card:ℝ) := by
  simp [Incidence.count,← sum_filter]

lemma zero (G : SimpleGraph V) (v : V) : Incidence.count G v v = 0 := by
  simp [Incidence.count]

lemma transposed (G : SimpleGraph V) (x y : V) :
    Incidence.count G x y = Incidence.count G y x := by
  unfold Incidence.count
  rw [G.adj_comm]

lemma add_vertex (G : SimpleGraph V) (m : v ∉ S) :
    ordered G (insert v S) = ordered G S + 2*(∑ w ∈ insert v S, Incidence.count G v w) := by
  have same : ∑ x ∈ S, Incidence.count G x v = ∑ x ∈ S, Incidence.count G v x :=
    sum_congr rfl fun x _ => transposed G x v
  simp only [ordered,sum_insert m,sum_add_distrib,same,zero]
  ring

lemma peel (G : SimpleGraph V) (S : Finset V)
    (no : ∀ A ⊆ S, ¬ Core G A q) : ordered G S ≤ 2*q*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · simp [ordered]
    have bad : ¬ ∀ v ∈ S, q ≤ ∑ w ∈ S, Incidence.count G v w :=
      fun f => no S Subset.rfl ⟨h,f⟩
    push Not at bad
    obtain ⟨v,m,a⟩ := bad
    have le := ih (S.erase v) (erase_ssubset m) (fun B s => no B (s.trans (erase_subset _ _)))
    have eq := add_vertex G (notMem_erase v S)
    rw [insert_erase m] at eq
    rw [eq]
    have ca : (S.card:ℝ) = ((S.erase v).card:ℝ)+1 := by
      exact_mod_cast (card_erase_add_one m).symm
    rw [ca]
    linarith only [a,le]

lemma Core.size (h : Core G S q) : q+1 ≤ (S.card:ℝ) := by
  obtain ⟨x,m⟩ := h.1
  have le := h.2 x m
  rw [degree_on] at le
  have sub : S.filter (G.Adj x) ⊆ S.erase x := by
    intro y a
    obtain ⟨b,n⟩ := mem_filter.mp a
    exact mem_erase.mpr ⟨n.ne.symm,b⟩
  have sz : ((S.filter (G.Adj x)).card:ℝ) + 1 ≤ S.card := by
    exact_mod_cast (Nat.add_le_add_right (card_le_card sub) 1).trans_eq (card_erase_add_one m)
  linarith only [le,sz]

structure Minimum (G : SimpleGraph V) (q : ℝ) (M : ℕ) : Prop where
  attains : ∃ A, Core G A q ∧ A.card = M
  least : ∀ S, Core G S q → M ≤ S.card

theorem minimum [Nonempty V] (reg : Regular G d) (es : ε ≤ 1/2) :
    ∃ M, Minimum G (2*ε*d) M := by
  let sets := (univ : Finset (Finset V)).filter fun S => Core G S (2*ε*d)
  have possible : (univ : Finset V) ∈ sets := by
    refine mem_filter.mpr ⟨mem_univ _,univ_nonempty,fun x _ => ?_⟩
    rw [Incidence.degree,reg]
    linarith only [mul_le_mul_of_nonneg_right es (Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨A,a,b⟩ := exists_min_image sets Finset.card ⟨_,possible⟩
  exact ⟨A.card,⟨A,(mem_filter.mp a).2,rfl⟩,
    fun S c => b S (mem_filter.mpr ⟨mem_univ _,c⟩)⟩

namespace Minimum
variable (h : Minimum G q M)
include h

lemma size : q+1 ≤ (M:ℝ) := by
  obtain ⟨A,r,eq⟩ := h.attains
  rw [← eq]
  exact r.size

lemma light (small : S.card < M) : ordered G S ≤ 2*q*S.card := by
  refine peel G S fun A sub r => ?_
  exact (small.not_ge ((h.least A r).trans (card_le_card sub)))

end Minimum

lemma row (u : Metric.Uniform G R (d:ℝ)) (v w : V) :
    R.w v w = Incidence.count G v w / (d:ℝ) := by
  by_cases h : G.Adj v w
  · rw [u.edge _ _ h,Incidence.count,if_pos h]
  rw [u.supp v w h,Incidence.count,if_neg h,zero_div]

lemma perturb (R W : Weight V) (mn : 0 ≤ μ) (ms : μ ≤ 1/2) (v : V) (Y : Finset V) :
    |(Metric.mix R W mn ms).mass v Y - R.mass v Y| ≤ μ := by
  have bd (T : Weight V) : 0 ≤ T.mass v Y ∧ T.mass v Y ≤ 1 :=
    ⟨sum_nonneg (fun y _ => T.nn v y),
      (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => T.nn v x)).trans_eq (T.stochastic v)⟩
  have eq : (Metric.mix R W mn ms).mass v Y = (1-μ)*R.mass v Y + μ*W.mass v Y := by
    simp only [Weight.mass,Metric.mix,Finset.mul_sum,sum_add_distrib]
  rw [eq,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (bd R).2 mn,mul_nonneg mn (bd W).1]
  linarith only [mul_le_mul_of_nonneg_left (bd W).2 mn,mul_nonneg mn (bd R).1]

theorem Minimum.thin (h : Minimum G (2*ε*d) M) (u : Metric.Uniform G R (d:ℝ))
    (mn : 0 ≤ μ) (ms : μ ≤ 1/2) (mix : P = Metric.mix R W mn ms)
    (margin : 4*ε+μ ≤ δ^2) : Small.Thin P (M:ℝ) δ := by
  intro Y small
  have dp := u.pos
  have le : ordered G Y ≤ 2*(2*ε*d)*Y.card := h.light (by exact_mod_cast small)
  have eq : ∑ v ∈ Y, R.mass v Y = ordered G Y / (d:ℝ) := by
    simp only [Weight.mass,row u,ordered,← Finset.sum_div]
  have b : (∑ v ∈ Y, R.mass v Y) ≤ 4*ε*Y.card := by
    rw [eq,div_le_iff₀ dp]
    linarith only [le]
  rw [mix]
  calc
    _ ≤ ∑ v ∈ Y, (R.mass v Y+μ) := sum_le_sum fun v _ =>
      sub_le_iff_le_add'.mp (abs_le.mp (perturb R W mn ms v Y)).2
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      linarith only [b,mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α := ℝ) Y.card)]

end VTHam.Layers.Dense
end
end

section
/-!
# A7. The small-set estimate for the actual screened extension

The binary input here is the indicator of S, before the majority rule
changes values outside the receiver. The proof hence uses the unrounded
three-step test from the common draw.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Sample VT73.Orientation
open VT73.Ten.Layers

namespace VTHam.Layers.Small
open Scores Extension Triples

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]
  {Q : I → Type} [∀ i, Fintype (Q i)]
  {m d : ℕ} {B k ε p μ δ M q : ℝ} {R P W : Weight V}
  {U D S : Finset V} {G : SimpleGraph V} {key : V → I} {color : I → Fin m}
  {a : V → V} {σ : V → ℝ} {law : (i : I) → Q i → ℝ}
  {L : J → Window Q key} {x : ∀ i, Q i}

lemma test {A : V → V → ℝ} {y : V → ℝ} {M : V → V → ℝ}
    (sm : Smoothing G R P (d:ℝ) μ) (conn : G.Connected)
    (reg : Regular G d) (l : Extension.Local A U R p)
    (dn : 0 ≤ δ) (tiny : (D.card:ℝ)*(200000/(μ*d*p)) ≤ δ/65536)
    (bias : Bias P M D p) (eq : y = fraction A U (sel S))
    (bound : |toll P (fun v w => Scores.hit U U v w - M v w) (dis y)| ≤
      (p^2*δ/16384)*P.energy (sel S)) :
    p^2*(mixed P univ univ y - δ*S.card) ≤ mixed P U U y := by
  have pp := l.pos
  have dp := sm.uniform.pos
  have mp := sm.pos
  have bits := sel_binary S
  obtain ⟨z,bit,near⟩ := sm.commonBit conn reg bits
  have small : P.energy (sel S) ≤ (S.card:ℝ) := Ten.Returns.bit_energy P S
  have h : Accurate D y z (200000/(μ*d*p)*P.energy (sel S)) (δ*S.card) := by
    refine ⟨by rw [eq]; exact l.unit bits,bit,?_,?_,?_⟩
    · intro v
      rw [eq]
      refine (l.bound bits bit (x := sel S) (fun _ _ => rfl) v).trans ?_
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (near v)
        (by norm_num : (0:ℝ) ≤ 2)) pp.le).trans_eq (by ring)
    · exact mul_nonneg (by positivity) (P.energy_nonneg _)
    rw [← mul_assoc]
    exact (mul_le_mul tiny small (P.energy_nonneg _) (by positivity)).trans_eq (by ring)
  have b := bound.trans (mul_le_mul_of_nonneg_left small (by positivity))
  refine le_trans ?_ (Scores.lower (U := U) h bias (b.trans_eq (by ring)))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg p)
  linarith only [mul_nonneg dn (Nat.cast_nonneg (α := ℝ) S.card)]

/-- The factor q can be taken to be t⁻⁸. -/
structure Room (D : Finset V) (p B k μ ε q : ℝ) (m d : ℕ) : Prop where
  qp : 0 < q
  qs : q ≤ 1
  nn : 0 ≤ ε
  screen : ε+2/(m:ℝ) ≤ q^4/4*p
  point : ε+μ ≤ q^4*p
  edge : 2/(m:ℝ)+μ ≤ p*q
  ice : (D.card:ℝ)*(200000/(μ*d*p)) ≤ q^4/65536
  test : 2*Triples.loss B k μ ε p m ≤ p^2*q^4/16384

def Sparse (P : Weight V) (U : Finset V) (p q M : ℝ) :=
  ∀ S : Finset V, S ⊆ U → 2*(S.card:ℝ) < M*(q^4)*p →
    (∑ v ∈ S, P.mass v S) ≤ 17*q*p*S.card

theorem sparse (u : Site G R P (d:ℝ) μ B key a σ)
    (conn : G.Connected) (reg : Regular G d)
    (c : Coloring R key color) (alloc : Allocation L law P σ D a)
    (mix : P = Metric.mix R W u.smooth.pos.le u.smooth.small)
    (clean : CleanTests (u.list c L) law k x) (j : J)
    (row : RowsOK R ((L j).chosen x) (L j).width ε)
    (room : Room D (L j).width B k μ ε q m d) (thin : Thin P M (q^4)) :
    Sparse P ((L j).chosen x) (L j).width q M := by
  let A := Data.screened R (fun v => color (key v))
  let U := (L j).chosen x
  let p := (L j).width
  let b : Option J := some j
  let request : Query J := .inl (b,b)
  have pp : 0 < p := (L j).pos
  have cap := (L j).cap
  have q4 : q^4 ≤ 1 := pow_le_one₀ room.qp.le room.qs
  have enough : ε + 2/(m:ℝ) ≤ p/2 := by
    change ε + 2/(m:ℝ) ≤ (L j).width/2
    linarith only [room.screen,mul_le_mul_of_nonneg_right q4 (L j).pos.le,(L j).pos]
  have l : Extension.Local A U R p := row.supply c pp enough
  have h : Cloud U A p (q^4) := cloud_screen row c pp cap (pow_nonneg room.qp.le _)
    q4 room.nn room.screen
  have near : ∀ v, P.mass v U ≤ p*(1+q^4) := by
    have le := row.mix u.smooth.pos.le u.smooth.small W
    rw [← mix] at le
    intro v
    unfold U p
    linarith only [(abs_le.mp (le v)).2,room.point]
  have pass := passes alloc.legal clean (j,request)
    (u.separated c L j request W u.smooth.pos.le u.smooth.small mix)
    (show (u.list c L (j,request)).OpenOn x U from fun _ _ => Iff.rfl)
    row pp cap room.nn enough
  intro S sub small
  let y := fraction A U (sel S)
  have mark := pass.edge l (sel_binary S) (y := y) rfl (u.shift_edge c L j b b)
  have bit := test u.smooth conn reg l (pow_nonneg room.qp.le _) room.ice
    (alloc.bias j) (show y = fraction A U (sel S) by rfl)
    (mark.trans (mul_le_mul_of_nonneg_right room.test (P.energy_nonneg _)))
  exact inside thin h room.qp room.qs sub small (l.unit (sel_binary S)) rfl near
    (fun v => (screening c u.smooth.pos.le u.smooth.small mix S v).trans
      (add_le_add le_rfl room.edge)) bit

end VTHam.Layers.Small
end
end

section
/-!
# A4. Anchor and label of a retained block

A vertex outside all retained blocks has a singleton cell. Within every
retained block the labels are the complete set of N positions.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Ten.Shortcuts
open VT73.Ten.Returns

namespace VTHam.Layers.Tiling

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {A B C F : Finset V} {U W : Finset (Finset V)}
  {P R : Weight V} {d μ L : ℝ} {N : ℕ} {e : G ≃g G} {v w : V}


def cell (U : Finset (Finset V)) (x : V) :=
  if h : x ∈ live U then ((present x).mp h).choose else {x}

lemma contains (U : Finset (Finset V)) (x : V) : x ∈ cell U x := by
  unfold cell
  split
  · rename_i h
    exact ((present x).mp h).choose_spec.2
  simp

lemma owned (h : v ∈ live U) : cell U v ∈ U := by
  rw [cell,dif_pos h]
  exact ((present _).mp h).choose_spec.1

def root (U : Finset (Finset V)) (x : V) :=
  (show (cell U x).Nonempty from ⟨x,contains _ _⟩).choose

lemma root_mem (U : Finset (Finset V)) (x : V) : root U x ∈ cell U x :=
  (show (cell U x).Nonempty from ⟨x,contains _ _⟩).choose_spec

lemma inactive (h : v ∉ live U) : root U v = v := by
  have u := root_mem U v
  simpa [cell,h] using u

namespace Pack
variable (p : Pack G P N L U)

include p
lemma owner (b : B ∈ U) (m : v ∈ B) : cell U v = B :=
  p.uniq _ (owned ((present _).mpr ⟨B,b,m⟩)) _ b _ (contains U v) m

lemma rooted (b : B ∈ U) (m : v ∈ B) : root U v ∈ B := by
  rw [← p.owner b m]
  exact root_mem U v

lemma inside : Within U (root U) := fun _ b _ h => p.rooted b h

lemma same_root (b : B ∈ U) (m : v ∈ B) (n : w ∈ B) :
    root U v = root U w := by
  have pick {A C : Finset V} (ha : A.Nonempty) (hc : C.Nonempty) (e : A = C) :
      ha.choose = hc.choose := by
    subst C
    rfl
  exact pick ⟨v,contains U v⟩ ⟨w,contains U w⟩ ((p.owner b m).trans (p.owner b n).symm)

lemma same_cell (x : V) : cell U (root U x) = cell U x := by
  by_cases m : x ∈ live U
  · exact p.owner (owned m) (root_mem U x)
  rw [inactive m]

lemma fiber_size (np : 0 < N) (x : V) : (fiber (root U) x).card ≤ N := by
  have sub : fiber (root U) x ⊆ cell U x := by
    intro y h
    rw [← (mem_filter.mp h).2,p.same_cell]
    exact contains U y
  refine (card_le_card sub).trans ?_
  by_cases m : x ∈ live U
  · exact (p.full _ (owned m)).le
  simpa [cell,m] using (show 1 ≤ N from np)

lemma col (np : 0 < N) (x : V) : (∑ v, if x = root U v then (1:ℝ) else 0) ≤ N := by
  have u : ((fiber (root U) x).card:ℝ) ≤ N := Nat.cast_le.mpr (p.fiber_size np x)
  rw [← sum_filter]
  simpa only [sum_const,nsmul_eq_mul,mul_one,fiber,eq_comm] using u

lemma visits (x : V) : ∃ w : G.Walk x (root U x), w.length ≤ 24*N := by
  by_cases m : x ∈ live U
  · exact p.close _ (owned m) x _ (contains U x) (root_mem U x)
  rw [inactive m]
  exact ⟨Walk.nil,by simp⟩

lemma loss (f : V → ℝ) (bin : Binary f) :
    (∑ v, gap f v (root U v)) ≤ L * P.energy f := by
  refine le_trans (le_of_eq ?_) (p.cost _ bin _ p.inside)
  symm
  refine sum_subset (subset_univ _) fun v _ h => ?_
  simp [gap,inactive h]

lemma identify (x : V) (m : (Triples.block (live U)ᶜ (root U) x).Nonempty) :
    Triples.block (live U)ᶜ (root U) x ∈ U := by
  have live' : x ∈ live U := by
    obtain ⟨v,h⟩ := m
    obtain ⟨a,b⟩ := mem_filter.mp h
    rw [compl_compl] at a
    exact (present _).mpr ⟨cell U v,owned a,b ▸ root_mem U v⟩
  have eq : Triples.block (live U)ᶜ (root U) x = cell U x := by
    ext y
    simp only [Triples.block,compl_compl,mem_filter]
    constructor
    · rintro ⟨m,h⟩
      rw [← h,p.same_cell]
      exact contains U y
    intro h
    obtain ⟨z,m⟩ := m
    have c := (mem_filter.mp m).2
    have h' : cell U x = cell U z := by rw [← c,p.same_cell]
    refine ⟨(present _).mpr ⟨_,owned live',h⟩,?_⟩
    exact (p.same_root (owned live') h (h'.symm ▸ contains U z)).trans c
  exact eq.symm ▸ owned live'

end Pack

def numbering (h : B.card = N) : (↥B ≃ Fin N) :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)

def stamp (np : 0 < N) (B : Finset V) (x : V) : Fin N :=
  if h : B.card = N ∧ x ∈ B then numbering h.1 ⟨x,h.2⟩ else ⟨0,np⟩

def label (np : 0 < N) (U : Finset (Finset V)) (x : V) := stamp np (cell U x) x

namespace Pack
variable (p : Pack G P N L U) (np : 0 < N)
include p

lemma label_eq (b : B ∈ U) (m : v ∈ B) :
    label np U v = numbering (p.full B b) ⟨v,m⟩ := by
  rw [label,p.owner b m,stamp,dif_pos ⟨p.full B b,m⟩]

lemma bijective (b : B ∈ U) : Set.BijOn (label np U) (↑B : Set V) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _,?_,?_⟩
  · intro v m w n h
    rw [p.label_eq np b m,p.label_eq np b n] at h
    exact congrArg Subtype.val ((numbering (p.full B b)).injective h)
  intro i _
  obtain ⟨⟨v,m⟩,eq⟩ := (numbering (p.full B b)).surjective i
  exact ⟨v,m,(p.label_eq np b m).trans eq⟩

lemma distinct (m : v ∈ live U) (eq : root U v = root U w)
    (same : label np U v = label np U w) : v = w := by
  have h : cell U v = cell U w := by rw [← p.same_cell v,eq,p.same_cell]
  exact (p.bijective np (owned m)).2.1 (contains U v) (show w ∈ cell U v by
    rw [h]; exact contains U w) same

end Pack
end VTHam.Layers.Tiling
end
end

section
/-! # Local placement accounting from unmodified ordinary and gate rows -/

noncomputable section

namespace VTHam.Join.Cancel.Rows

open Set SimpleGraph Columns Chvatal Exits
open scoped Classical

variable {V : Type*} [Fintype V] {G K A Γ Δ J L : SimpleGraph V} {X Z W : Set V}
    {n m : ℕ} {P : CyclePacking Γ J Z n} {Q : CyclePacking Δ L W m}
    {Y O D : SimpleGraph V}

/-- Three reference matchings followed by the paths, their default
ordinary matching, the extensions and the held pairs. -/
def stage (o : Ordinary G K X P) (Y O D B T : SimpleGraph V) : Stage V :=
  ⟨Y,O,D,o.path.graph,P.old,B,T⟩

def firstStage (o : Ordinary G K X P) (Y O : SimpleGraph V) :=
  stage o Y O ⊥ ⊥ ⊥

def secondStage (o : Ordinary G K X P) (q : Gate G A o.free Q) (Y O D : SimpleGraph V) :=
  stage o Y O D q.path.graph q.aPairs

lemma basic (o : Ordinary G K X P) (B T : SimpleGraph V)
    (hy : valency Y = mass X) (ho : valency O = mass Z) :
    OrdinaryData (stage o Y O D B T) o.path.path Z o.free := by
  refine ⟨o.path.apart,piece o,?_,ho,rfl,?_⟩
  · rw [source]; exact hy
  · change valency P.old = mass (o.path.tips ∪ o.free)
    rw [covered]
    exact match_degree P.default_match

def firstPlacement (o : Ordinary G K X P) (hy : valency Y = mass X)
    (ho : valency O = mass Z) : Placement (firstStage o Y O) o.unused o.free := by
  rw [← spare_ordinary o]
  exact (basic (D := ⊥) o ⊥ ⊥ hy ho).first rfl rfl rfl

def secondPlacement (o : Ordinary G K X P) (q : Gate G A o.free Q)
    (hy : valency Y = mass X) (ho : valency O = mass Z) (hd : valency D = mass W)
    (off : Disjoint Z W) :
    Placement (secondStage o q Y O D) (o.unused ∪ q.unused) q.path.tips := by
  rw [← spare_ordinary o,← spare_gate q]
  exact (basic (D := D) o q.path.graph q.aPairs hy ho).second q.path.apart (source q.path)
    hd rfl (match_degree q.a_matching) (gate_piece q) off

omit [Fintype V] in
lemma first_adjust (o : Ordinary G K X P) (S U : Set V) :
    U ∪ (o.free ∪ S) ∪ o.unused = U ∪ ((Z \ o.path.used) ∪ S) := by
  rw [← remaining o]
  ac_rfl

lemma second_adjust (o : Ordinary G K X P) (q : Gate G A o.free Q) (U : Set V) :
    U ∪ q.path.tips ∪ (o.unused ∪ q.unused) ∪ q.path.used =
      U ∪ ((Z \ o.path.used) ∪ (W \ q.aPoints)) := by
  have le : q.path.tips ⊆ q.path.used := fun _ h => q.path.ends_used (.inr h)
  have eq : U ∪ q.path.tips ∪ (o.unused ∪ q.unused) ∪ q.path.used =
      U ∪ (o.unused ∪ (q.path.used ∪ q.unused)) := by
    calc
      _ = U ∪ (o.unused ∪ (q.path.tips ∪ q.path.used ∪ q.unused)) := by ac_rfl
      _ = _ := by rw [Set.union_eq_self_of_subset_left le]
  rw [eq,gate_remainder,← remaining o]
  ac_rfl

lemma meet (o : Ordinary G K X P) (q : Gate G A o.free Q)
    {U : Set V} (off : Disjoint Z W) (outer : Disjoint U (Z ∪ W)) :
    (U ∪ q.path.tips ∪ (o.unused ∪ q.unused)) ∩ q.path.used = q.path.tips := by
  have low : q.path.used ⊆ o.free ∪ W := by
    intro x h
    rcases q.used_subset h with e | e | e
    · exact .inl e
    · exact .inr e.1
    · exact .inr (Q.cover (q.b_covered e))
  ext x
  constructor
  · rintro ⟨(hx|hx)|hx|hx,hu⟩
    · exact (Set.disjoint_left.mp outer hx (Set.union_subset_union o.free_subset
        (Set.Subset.refl W) (low hu))).elim
    · exact hx
    · rcases low hu with h|h
      · exact (hx.1.2 h.1).elim
      · exact (Set.disjoint_left.mp off hx.1.1 h).elim
    · exact (hx.2 hu).elim
  · exact fun hx => ⟨.inl (.inr hx),q.path.ends_used (.inr hx)⟩

end VTHam.Join.Cancel.Rows
end
end

section
/-! # Last-column attachments and B extensions -/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns Target
open scoped Classical

variable {V : Type*} {T E Y I W A U D : Set V} {r : V → ℕ} {c : ℕ}
    {K Z N R G F H : SimpleGraph V} {σ : V → ℝ}

/-- The first mixed layer U is the positive part of T together with
the negative part of Y. The layer D is the other half. -/
structure Channels (σ : V → ℝ) (U D T Y : Set V) : Prop where
  apart : Disjoint T Y
  covered : U ∪ D = T ∪ Y
  left : ∀ x ∈ T, column σ U x = 1
  right : ∀ x ∈ Y, column σ U x = -1

lemma channels (apart : Disjoint T Y)
    (u : ∀ x, x ∈ U ↔ x ∈ T ∧ σ x = 1 ∨ x ∈ Y ∧ σ x ≠ 1)
    (d : ∀ x, x ∈ D ↔ x ∈ T ∧ σ x ≠ 1 ∨ x ∈ Y ∧ σ x = 1) :
    Channels σ U D T Y := by
  refine ⟨apart,?_,?_,?_⟩
  · ext x
    simp only [Set.mem_union,u,d]
    tauto
  · intro x hx
    by_cases h : σ x = 1 <;>
      simp [column,polarity,u,h,hx,Set.disjoint_left.mp apart hx]
  · intro x hx
    by_cases h : σ x = 1 <;>
      simp [column,polarity,u,h,hx,Set.disjoint_right.mp apart hx]

lemma Channels.test (a : Channels σ U D T Y) {N i : ℕ} (hi : i+1 < N)
    (prev : ∀ x ∈ T, r x = railRank N i true)
    (next : ∀ x ∈ Y, r x = railRank N (i+1) false) : RankTest r (2*N) σ U D := by
  refine rankTest hi ?_
  intro x hx
  rw [a.covered] at hx
  rcases hx with h|h
  · simp [a.left _ h,prev _ h]
  · simp [a.right _ h,next _ h]

variable [Fintype V]

/-- This covers the last insertion before the Y-attachments. It has
no outside vertices, so it is just a matching between the two columns. -/
def Panel.terminalStep (r : V → ℕ) (c : ℕ) (d : valency K = mass (T ∪ Y))
    (apart : Disjoint T Y)
    (cross : ∀ ⦃x y⦄, K.Adj x y → (x ∈ T ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ T)) :
    Panel r c ⊥ K K (T ∪ Y) T Y where
  fixed := Segments.of_matching d
  apart := apart
  small x := by rw [d]; omega
  mate := otherEnd K
  stays h := otherEnd_stays d h
  back _ := otherEnd_back d _
  ne h := (otherEnd_adj d h).ne
  terminal h := ((cross (otherEnd_adj d (.inr h))).resolve_left
    fun e => Set.disjoint_right.mp apart h e.1).2
  path h := (otherEnd_adj d h).reachable
  short h := ⟨.cons (otherEnd_adj d h) .nil,by simp⟩
  rise hx hy := False.elim (Set.disjoint_left.mp apart hy
    ((cross (otherEnd_adj d (.inl hx))).resolve_right
      fun e => Set.disjoint_left.mp apart hx e.1).2)
  gate _ e := False.elim e

def lastColumn (r : V → ℕ) (c : ℕ) (d : valency K = mass (T ∪ Y))
    (apart : Disjoint T Y)
    (cross : ∀ ⦃x y⦄, K.Adj x y → (x ∈ T ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ T))
    (b : Harness Z N W Y E) (meet : (T ∪ Y) ∩ W = Y)
    (ordinary : ∀ ⦃x y⦄, x ∈ E → ¬R.Adj x y) :
    Panel r c R (K ⊔ Z) (K ⊔ N) (T ∪ Y ∪ W) T E :=
  (Panel.terminalStep r c d apart cross).extend b meet
    (fun _ _ e => (cross e).imp And.left And.right)
    (fun _ h => otherEnd_adj d (.inr h)) ordinary

/-- It suffices to take a perfect matching on each mixed layer. -/
lemma Channels.paired (a : Channels σ U D T Y) (sep : Disjoint U D)
    (one : valency F = mass U) (two : valency H = mass D)
    (side : Cross σ (F ⊔ H)) :
    valency (F ⊔ H) = mass (T ∪ Y) ∧
      ∀ ⦃x y⦄, (F ⊔ H).Adj x y → (x ∈ T ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ T) := by
  have off : Disjoint F H := SimpleGraph.disjoint_left.mpr
    fun _ _ e f => Set.disjoint_left.mp sep (vertex_of_mass one e) (vertex_of_mass two f)
  have total : valency (F ⊔ H) = mass (T ∪ Y) := by
    funext v
    rw [valency_sup off,one,two,← a.covered,mass_union sep]
  refine ⟨total,?_⟩
  intro x y e
  have neg : polarity σ x = -polarity σ y := by
    have := side e
    unfold polarity
    split_ifs <;> first | omega | tauto
  have pair : column σ U x = -column σ U y := by
    rcases e with f|f
    · simp only [column,vertex_of_mass one f,vertex_of_mass one f.symm,ite_true,neg]
    · have hx := Set.disjoint_right.mp sep (vertex_of_mass two f)
      have hy := Set.disjoint_right.mp sep (vertex_of_mass two f.symm)
      simp [column,hx,hy,neg]
  rcases vertex_of_mass total e with hx|hx <;> rcases vertex_of_mass total e.symm with hy|hy
  · rw [a.left _ hx,a.left _ hy] at pair
    omega
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hx,hy⟩
  · rw [a.right _ hx,a.right _ hy] at pair
    omega

/-- Follow a B-extension from the ordinary cycle to its remote tip,
then use the column edge supplied by the insertion. -/
def Site.extended (h : Site U D I Y ∅) (sub : A ⊆ Y)
    (first : Realized G U (firstDemand I A ∅) F)
    (second : Realized G D (copies (channel I (Y \ A))) H)
    (side : Cross σ G) (test : RankTest r c σ U D)
    (b : Harness Z N W Y E) (meet : (U ∪ D ∪ Y ∪ I) ∩ W = Y)
    (ordinary : ∀ ⦃x y⦄, x ∈ E → ¬R.Adj x y) :
    Panel r c R ((F ⊔ H) ⊔ Z) ((F ⊔ H) ⊔ N) (U ∪ D ∪ Y ∪ I ∪ W) (U ∪ D) E := by
  let base := h.panel (R := ⊥) sub first second side test (fun _ _ _ e => False.elim e)
  have touch (x) (hx : x ∈ Y ∪ (∅ : Set V)) : (F ⊔ H).Adj x (base.mate x) := by
    have paths := h.unpaired sub first second
    have pair : (endPairs (F ⊔ H)).Adj x (base.mate x) := otherEnd_adj paths.paired (.inr hx)
    rcases h.unpaired_tip sub first second pair hx with e|e
    · exact .inl e.2.2
    · exact .inr e.2.2
  have hit : ∀ ⦃x y⦄, (F ⊔ H).Adj x y → x ∈ U ∪ D ∨ y ∈ U ∪ D := by
    rintro x y (e|e)
    · exact (first.contact e).imp Or.inl Or.inl
    · exact (second.contact e).imp Or.inr Or.inr
  have bh : Harness Z N W (Y ∪ ∅) E := by simpa only [Set.union_empty] using b
  have inter : (U ∪ D ∪ (Y ∪ ∅) ∪ I) ∩ W = Y ∪ ∅ := by
    simpa only [Set.union_empty] using meet
  simpa only [Set.union_empty] using base.extend bh inter hit touch ordinary

end VTHam.Join.Cancel
end
end

section
/-!
The sampled cut price is exactly the cardinality of the oriented cut
used to invoke the conflict-free tree theorem.
-/

namespace VTHam.Widths
noncomputable section
open SimpleGraph Exits Finset VTHam.Layers
open VT73 VT73.Orientation VT73.Ten.Layers
open scoped Classical

variable {V : Type} [Fintype V] {G J : SimpleGraph V} {U : Set V} {t : ℕ}

lemma price_card (inside : ∀ ⦃x y⦄, J.Adj x y → x ∈ U)
    (A : Set V) (sub : A ⊆ U) :
    Paper.price J (sel A.toFinset) = ((cutEdges J U A).ncard : ℝ) := by
  have le : A.toFinset ⊆ U.toFinset := fun _ hv =>
    Set.mem_toFinset.mpr (sub (Set.mem_toFinset.mp hv))
  have eq : (U \ A).toFinset = U.toFinset \ A.toFinset := by ext; simp
  have paid (v : V) :
      ((J.neighborSet v).ncard : ℝ) = ∑ w ∈ U.toFinset, Incidence.count J v w := by
    rw [← Incidence.degree]
    apply Eq.symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro w _ hn
    exact ite_eq_right (fun e : J.Adj v w => hn (Set.mem_toFinset.mpr (inside e.symm)))
  refine add_right_cancel ((Incidence.cut_price J A.toFinset).trans ?_)
  rw [cutEdges_count, eq, Incidence.ordered]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [paid]
  exact (Finset.sum_sdiff le (f := Incidence.count J v)).symm

/-- Exactly the finite-set output supplied by the internal sampler. -/
structure TreeCuts (G J : SimpleGraph V) (U : Set V) (t : ℕ) : Prop where
  sub : J ≤ G
  inside : ∀ x y, J.Adj x y → x ∈ U.toFinset
  degree : ∀ x, ((J.neighborSet x).ncard : ℝ) ≤ 2 * t
  cuts : ∀ S ⊆ U.toFinset, 64 ≤ S.card → 64 ≤ (U.toFinset \ S).card →
    32 * (t:ℝ) ≤ Paper.price J (sel S)

namespace TreeCuts

variable (c : TreeCuts G J U t)

def support : TreeSupport G U t where
  graph := J
  sub := c.sub
  inside := fun _ _ e => Set.mem_toFinset.mp (c.inside _ _ e)
  degree := fun x => by exact_mod_cast c.degree x
  cuts := by
    intro A sub left right
    rw [Set.ncard_eq_toFinset_card'] at left right
    have le : A.toFinset ⊆ U.toFinset := fun _ hv =>
      Set.mem_toFinset.mpr (sub (Set.mem_toFinset.mp hv))
    have eq : (U \ A).toFinset = U.toFinset \ A.toFinset := by ext; simp
    rw [eq] at right
    have h := c.cuts _ le left right
    rw [price_card (U := U) (fun _ _ e => Set.mem_toFinset.mp (c.inside _ _ e)) A sub] at h
    exact_mod_cast h

end TreeCuts

end
end VTHam.Widths
end

section
/-!
# Frequent edges in images of a minimum core

Count images with one index for each automorphism. At a given vertex,
the internal degrees in the images containing it give a lower bound
on the sum of incident multiplicities. Applying the same count to a
subgraph gives the packing estimate after peeling each intersection.
-/

noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace VTHam.Layers.Dense
open Incidence VT73 VT73.Six VT73.Simplified

variable {V : Type} [Fintype V] {G H J : SimpleGraph V} {ε q : ℝ} {d M : ℕ}

structure Frequent (G H : SimpleGraph V) (d M : ℕ) (ε : ℝ) : Prop where
  sub : H ≤ G
  degree : ∃ n, Regular H n ∧ ε*d ≤ (n:ℝ)
  sparse : ∀ J : SimpleGraph V, J ≤ H → ∀ (S : Finset V) (c : ℝ),
    (∀ A ⊆ S, A.card ≤ M → ¬Core J A c) → ordered J S ≤ 2*c*(1/ε)*S.card

section Multiplicities
variable {Ω : Type} [Fintype Ω] {A : Ω → Set V}

omit [Fintype V] in
/-- Count triples with fixed first endpoint x, second endpoint in S,
and both endpoints in the indexed set. -/
private lemma incident_sum (G : SimpleGraph V) (A : Ω → Set V) (x : V) (S : Finset V) :
    (∑ y ∈ S, together A x y * Incidence.count G x y) =
      ∑ i, hit (A i) x * ∑ y ∈ S with y ∈ A i, Incidence.count G x y := by
  simp_rw [together, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases m : y ∈ A i <;> simp [hit, m]

/-- Each unretained edge contributes less than the threshold.
A retained edge contributes at most the number of sets through x. -/
private lemma upper_at (ep : 0 < ε) (qp : 0 < q) (uniform : ∀ x, total A x = q)
    (keep : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ ε*q ≤ together A x y) (x : V) :
    (∑ y, together A x y * Incidence.count G x y) ≤
      ε * q * (G.neighborSet x).ncard + q * (H.neighborSet x).ncard := by
  rw [← Incidence.degree, ← Incidence.degree, Finset.mul_sum, Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases e : G.Adj x y
  · by_cases f : H.Adj x y
    · have le : together A x y ≤ q := by
        rw [← uniform x]
        refine sum_le_sum fun i _ => ?_
        by_cases a : x ∈ A i <;> by_cases b : y ∈ A i <;> simp [hit, a, b]
      simp only [Incidence.count, ite_eq_left e, ite_eq_left f, mul_one]
      exact le_add_of_nonneg_of_le (mul_nonneg ep.le qp.le) le
    · have small : together A x y < ε*q :=
        lt_of_not_ge fun h => f ((keep x y).mpr ⟨e, h⟩)
      simpa [Incidence.count, e, f] using small.le
  · have absent : ¬H.Adj x y := fun h => e ((keep x y).mp h).1
    simp [Incidence.count, e, absent]

/-- The same multiplicities give an upper bound on any subgraph
once every intersection can be peeled. -/
private lemma peel_intersections (ep : 0 < ε) (qp : 0 < q)
    (uniform : ∀ x, total A x = q) (size : ∀ i, (A i).ncard ≤ M)
    (many : ∀ x y, J.Adj x y → ε*q ≤ together A x y)
    (S : Finset V) (c : ℝ) (none : ∀ B ⊆ S, B.card ≤ M → ¬Core J B c) :
    ordered J S ≤ 2*c*(1/ε)*S.card := by
  let B (i : Ω) := S.filter (fun x => x ∈ A i)
  have local_bound (i : Ω) : ordered J (B i) ≤ 2*c*(B i).card := by
    apply peel
    intro C sub
    have part : (↑C : Set V) ⊆ A i := fun _ hx => (mem_filter.mp (sub hx)).2
    have bound : C.card ≤ M := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard part).trans (size i)
    exact none C (sub.trans (filter_subset _ _)) bound
  have vertices : (∑ i, ((B i).card : ℝ)) = (S.card : ℝ)*q := by
    have card (i : Ω) : ((B i).card : ℝ) = ∑ x ∈ S, hit (A i) x := by
      simp [B, hit]
    simp_rw [card]
    rw [sum_comm]
    change (∑ x ∈ S, total A x) = _
    simp [uniform]
  have row (x : V) : ε*q * (∑ y ∈ S, Incidence.count J x y) ≤
      ∑ i, hit (A i) x * ∑ y ∈ B i, Incidence.count J x y := by
    rw [← incident_sum J A x S, Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases h : J.Adj x y
    · simpa [Incidence.count, h] using many x y h
    simp [Incidence.count, h]
  have edges : ε*q * ordered J S ≤ ∑ i, ordered J (B i) := by
    rw [ordered, Finset.mul_sum]
    refine (sum_le_sum (fun x _ => row x)).trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [ordered, B, hit, ite_mul, one_mul, zero_mul, sum_filter]
  have peeled := sum_le_sum (s := univ) (fun i _ => local_bound i)
  rw [← Finset.mul_sum, vertices] at peeled
  apply le_of_mul_le_mul_left _ (mul_pos ep qp)
  exact (edges.trans peeled).trans_eq (by field_simp)

end Multiplicities

/-- The internal degree at x in the preimage is the degree at φ(x)
in the original set. -/
private lemma pull_degree (X : Finset V) (φ : G ≃g G) (x : V) :
    (∑ y with y ∈ copies G (↑X : Set V) φ, Incidence.count G x y) =
      ∑ z ∈ X, Incidence.count G (φ x) z := by
  refine sum_bij (fun y _ => φ y) ?_ ?_ ?_ ?_
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ e => φ.injective e
  · intro z hz
    obtain ⟨y, rfl⟩ := φ.surjective z
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
  · intro y _
    simp only [Incidence.count, φ.map_adj_iff]

private lemma lower_at [Fintype (G ≃g G)] {X : Finset V}
    (core : Core G X (2*ε*d)) (x : V) :
    2*ε*d * total (copies G (↑X : Set V)) x ≤
      ∑ y, together (copies G (↑X : Set V)) x y * Incidence.count G x y := by
  rw [incident_sum, total, Finset.mul_sum]
  refine sum_le_sum fun φ _ => ?_
  rw [pull_degree]
  by_cases m : φ x ∈ X
  · simpa [hit, copies, m] using core.2 (φ x) m
  simp [hit, copies, m]

theorem Minimum.frequent (h : Minimum G (2*ε*d) M) (ep : 0 < ε)
    (vt : VertexTransitive G) (reg : Regular G d) :
    ∃ H, Frequent G H d M ε := by
  letI : Fintype (G ≃g G) := Fintype.ofInjective (fun e : G ≃g G => (e : V → V)) (by
    intro e f eq
    ext v
    exact congrFun eq v)
  obtain ⟨X,core,hX⟩ := h.attains
  obtain ⟨x,hx⟩ := core.1
  let A := copies G (↑X : Set V)
  obtain ⟨q,qp,uniform⟩ := uniform_copies vt (show (↑X : Set V).Nonempty from ⟨x,hx⟩)
  let H := Six.frequent G A (ε*q) 1
  have keep : ∀ v w, H.Adj v w ↔ G.Adj v w ∧ ε*q ≤ together A v w := by
    intro v w
    change (G.Adj v w ∧ ε*q ≤ 1 * together A v w) ↔ _
    rw [one_mul]
  have size : ∀ i, (A i).ncard ≤ M := by
    intro i
    rw [show A i = copies G (↑X : Set V) i by rfl, copies_card, Set.ncard_coe_finset, hX]
  refine ⟨H, fun _ _ a => ((keep _ _).mp a).1, ?_, ?_⟩
  · have trans : VertexTransitive H := frequent_transitive vt (↑X : Set V) (ε*q) 1
    refine ⟨_,trans.regular x,?_⟩
    have lo := lower_at core x
    rw [uniform x] at lo
    have hi := upper_at ep qp uniform keep x
    rw [reg x] at hi
    apply le_of_mul_le_mul_left _ qp
    linarith only [lo,hi]
  · intro J sub S c none
    exact peel_intersections ep qp uniform size (fun v w a => ((keep v w).mp (sub a)).2) S c none

end VTHam.Layers.Dense
end
end

section
/-!
# A7. Counting labelled inputs at a vertex and inside an arbitrary set

A deferred candidate is one oriented edge, indexed by its layer. Before
summing across layers the factor for a small set is its intersection
with the layer, even when the sets being counted overlap.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation
open VT73.Ten.Layers VT73.Nine.Interface

namespace VTHam.Layers.Marked
open Extension Sampling Incidence

variable {V : Type} [Fintype V] {U : Finset V} {G : SimpleGraph V}
  {P R : Weight V} {p q d μ τ k M : ℝ} {σ : V → ℝ} {t : ℕ}
  {sm : Smoothing G R P d μ} {a : Choice sm τ} {s : Calibrated P σ U p}
  {B : Finset ↥(arcs P U σ)}

def live (B : Finset ↥(arcs P U σ)) (i : ↥(arcs P U σ)) := decide (i ∈ B)

def src (i : ↥B) : V := i.val.val.1
def dst (i : ↥B) : V := i.val.val.2

lemma edge (s : Sides P σ) (i : ↥B) : (graph (live B) s).Adj (src i) (dst i) := by
  have h : kept (live B) i.val = 1 := by simp [live,Nine.Interface.kept,Sample.Draw.pick,i.property]
  exact Choice.live_edge (k := 1) s (live B) (i := i.val) (by simp [normalized,h])

lemma ne (s : Sides P σ) (i : ↥B) : src i ≠ dst i := (edge s i).ne
lemma src_mem (i : ↥B) : src i ∈ U := (arc_data i.val).1.1
lemma dst_mem (i : ↥B) : dst i ∈ U := (arc_data i.val).1.2

lemma same {i j : ↥B} (h : src i = src j) (e : dst i = dst j) : i = j :=
  Subtype.ext (Subtype.ext (Prod.ext h e))

def incident (B : Finset ↥(arcs P U σ)) (v : V) : Set ↥B :=
  {i | v = src i ∨ v = dst i}

def internal (B : Finset ↥(arcs P U σ)) (A : Set V) : Set ↥B :=
  {i | src i ∈ A ∧ dst i ∈ A}

lemma degree (s : Sides P σ) (v : V) (B : Finset ↥(arcs P U σ)) :
    (incident B v).ncard ≤ ((graph (live B) s).neighborSet v).ncard := by
  let next (i : ↥B) := if σ v = 1 then dst i else src i
  let J := graph (live B) s
  have check (i : ↥B) (mem : i ∈ incident B v) :
      (src i = v ∧ σ v = 1) ∨ (dst i = v ∧ σ v ≠ 1) := by
    rcases mem with h|h
    · exact Or.inl ⟨h.symm,by rw [h]; exact (arc_data i.val).2.1⟩
    have l := (arc_data i.val).2.1
    have opp := s.opposite _ _ (arc_pos i.val)
    refine Or.inr ⟨h.symm,?_⟩
    rw [h]
    change σ i.val.val.2 ≠ 1
    linarith only [l,opp]
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
  refine card_le_card_of_injOn next ?_ ?_
  · intro i hi
    have m := check i (Set.mem_toFinset.mp hi)
    apply Set.mem_toFinset.mpr
    change J.Adj v (next i)
    rcases m with ⟨h,l⟩|⟨h,l⟩
    · rw [show next i = dst i from if_pos l,← h]; exact edge s i
    rw [show next i = src i from if_neg l,← h]; exact (edge s i).symm
  intro i hi j hj eq
  have l := check i (Set.mem_toFinset.mp hi)
  have r := check j (Set.mem_toFinset.mp hj)
  by_cases v1 : σ v = 1
  · simp only [ne_eq,v1,not_true_eq_false,and_true,and_false,or_false] at l r
    exact same (l.trans r.symm) (by simpa only [next,if_pos v1] using eq)
  simp only [ne_eq,v1,not_false_eq_true,and_true,and_false,false_or] at l r
  exact same (by simpa only [next,if_neg v1] using eq) (l.trans r.symm)

lemma inside (s : Sides P σ) (A : Set V) (B : Finset ↥(arcs P U σ)) :
    ((internal B A).ncard:ℝ) ≤ ordered (graph (live B) s) (A ∩ ↑U).toFinset := by
  let S := (A ∩ (↑U : Set V)).toFinset
  let J := graph (live B) s
  let E := (S ×ˢ S).filter fun uv => J.Adj uv.1 uv.2
  have le : (internal B A).toFinset.card ≤ E.card := by
    refine card_le_card_of_injOn (fun i => (src i,dst i)) ?_ ?_
    · intro i hi
      have mem : i ∈ internal B A := Set.mem_toFinset.mp hi
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨Set.mem_toFinset.mpr ⟨mem.1,src_mem _⟩,Set.mem_toFinset.mpr ⟨mem.2,dst_mem _⟩⟩,
        edge s i⟩
    intro i _ j _ eq
    exact same (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  rw [Set.ncard_eq_toFinset_card']
  refine (Nat.cast_le.mpr le).trans_eq ?_
  change (E.card:ℝ) = ordered J S
  have h : (E.card:ℝ) = ∑ uv ∈ E, (1:ℝ) := by simp
  rw [h]
  unfold E
  rw [sum_filter,sum_product]
  rfl

lemma deferred (s : Calibrated P σ U p) (a : Choice sm τ)
    (kp : 0 < k) (rate : τ ≤ p) (small : quarter (k^32)*15265 ≤ 1/8)
    (h : (a.frame U σ).Deferred (Choice.base P U σ p) k B) :
    InternalSample a s (k^32) (live B) := by
  have eq : normalized (k^32) (live B) = candidate B k := by
    funext i
    by_cases m : i ∈ B <;> simp [normalized,live,Nine.Interface.kept,Sample.Draw.pick,m,candidate]
  exact ⟨rate,by positivity,small,by rw [eq]; exact h.first⟩

lemma power (k : ℝ) (kp : 0 < k) : quarter (k^32) = 1/k^8 := by
  have h : k^32 = ((k^8)^2)^2 := by ring
  rw [quarter,h,Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]

lemma degree_bound (sample : InternalSample a s ((t:ℝ)^32) (live B))
    (tiny : quarter ((t:ℝ)^32) * 162 ≤ 1/100) (v : V) :
    (incident B v).ncard ≤ 2*t^32 := by
  by_cases hv : v ∈ U
  · have h : Sampling.mass P ⊤ U v / p ≤ 199/100 := by
      rw [full_mass sm v hv]
      linarith only [(abs_le.mp (s.near _ hv)).1]
    have raw := sample.support.max_degree sm a.small tiny h
    exact (degree s.sides v B).trans (by exact_mod_cast raw)
  have eq : incident B v = ∅ := by
    ext i
    exact iff_of_false (fun h => by
      rcases h with a|b
      · exact hv (a.symm ▸ src_mem i)
      · exact hv (b.symm ▸ dst_mem i)) id
  simp [eq]

theorem sparse_bound (sample : InternalSample a s ((t:ℝ)^32) (live B))
    (tp : 1 ≤ t) (eq : q = 1/(t:ℝ)^8)
    (rows : ∀ v ∈ U, |P.mass v U-p| ≤ q*p)
    (thin : Small.Sparse P U p q M) (A : Set V)
    (small : 2*(A.ncard:ℝ) < M*q^4*p) :
    (internal B A).ncard ≤ 16000*t^24*(A ∩ ↑U).ncard := by
  let S := (A ∩ (↑U : Set V)).toFinset
  have sub : S ⊆ U := fun _ h => (Set.mem_toFinset.mp h).2
  have le : S.card ≤ A.ncard := by
    rw [show S.card = (A ∩ (↑U : Set V)).ncard from
      (Set.ncard_eq_toFinset_card' _).symm]
    exact Set.ncard_le_ncard Set.inter_subset_left
  have sz : 2*(S.card:ℝ) < M*q^4*p :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)) small
  have one : (1:ℝ) ≤ t := by exact_mod_cast tp
  have pos : (0:ℝ) < t := zero_lt_one.trans_le one
  have qp : 0 ≤ q := by rw [eq]; positivity
  have qs : q ≤ 1 := by rw [eq]; exact
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ one)).trans_eq one_div_one
  have h := Incidence.internal sample sub (fun v hv => rows v (sub hv))
    (thin S sub sz) qp qs (by rw [eq,power _ pos])
  have hh := (inside s.sides A B).trans h
  rw [power _ pos] at hh
  have raw : ((internal B A).ncard:ℝ) ≤ 16000*(t:ℝ)^24*S.card :=
    hh.trans_eq (by field_simp)
  rw [Set.ncard_eq_toFinset_card' (A ∩ (↑U : Set V))]
  exact_mod_cast raw

end VTHam.Layers.Marked
end
end

section
/-!
# A7. Connectivity and small cuts in the ordinary support

An ambient extension of a cheap internal cut has small energy, so the
same common bit as in A3 singles out a small side of the original cut.
-/

noncomputable section
open Finset Real SimpleGraph
open scoped Classical
open VT73 VT73.Orientation VT73.Ten.Layers

namespace VTHam.Layers.Incidence
open Extension Sampling Sampling.Choice

variable {V : Type} [Fintype V] {U S : Finset V} {G J : SimpleGraph V}
  {P R : Weight V} {p q e μ τ k M : ℝ} {d : ℕ} {σ : V → ℝ}
  {sm : Smoothing G R P (d:ℝ) μ} {a : Choice sm τ}
  {s : Calibrated P σ U p} {z : ↥(arcs P U σ) → Bool}

lemma constant (sm : Smoothing G R P (d:ℝ) μ) (conn : G.Connected)
    {F : V → ℝ} (zero : P.energy F = 0) (v w : V) : F v = F w :=
  (Metric.arcs G).constant_of_energy_zero sm.positive.half_pos
    (Metric.arcs_connected conn) ((sm.support.energy F).trans zero) v w

lemma no_cut (sample : InternalSample a s k z) (conn : G.Connected)
    {x : V → ℝ} (bin : Binary x) (zero : Paper.price (graph z s.sides) x = 0)
    (v w : V) (hv : v ∈ U) (hw : w ∈ U) : x v = x w := by
  obtain ⟨y,e,h,_,up⟩ := s.inspect x bin
  have low := price_low sample h up
  rw [zero,zero_div] at low
  have en : e = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right low (by linarith only [sample.small])) h.nonneg
  have high := h.global_bounds.1
  rw [en,zero_div,mul_zero] at high
  have eq := constant sm conn (le_antisymm high (P.energy_nonneg _)) v w
  simpa [Extension.extend,hv,hw] using eq

theorem connected (sample : InternalSample a s k z) (conn : G.Connected)
    (nonempty : U.Nonempty) : (localGraph s.sides z).Connected := by
  let J := localGraph s.sides z
  have : Nonempty ↥U := nonempty.coe_sort
  refine ⟨?_⟩
  intro v w
  let f := sel (univ.filter (J.Reachable v))
  let F := pad U f
  have zero : Paper.price (graph z s.sides) F = 0 := by
    unfold Paper.price
    rw [div_eq_zero_iff]
    refine Or.inl (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_)
    split
    · rename_i edge
      let u : ↥U := ⟨x,graph_inside s.sides z _ _ edge⟩
      let t : ↥U := ⟨y,graph_inside s.sides z _ _ edge.symm⟩
      have h : J.Adj u t := edge
      have eq : J.Reachable v u ↔ J.Reachable v t :=
        ⟨fun b => b.trans h.reachable,fun b => b.trans h.symm.reachable⟩
      change |pad U f u - pad U f t| = 0
      rw [pad_on,pad_on]
      simp [f,sel,eq]
    rfl
  have eq := no_cut sample conn (pad_binary (sel_binary _)) zero v w v.property w.property
  change pad U f v = pad U f w at eq
  rw [pad_on,pad_on] at eq
  change J.Reachable v w
  by_contra no
  simp [f,sel,no] at eq

lemma flip_cut (s : Sides P σ) (z : ↥(arcs P U σ) → Bool) (S : Finset V) :
    Paper.price (graph z s) (sel (U \ S)) = Paper.price (graph z s) (sel S) := by
  unfold Paper.price
  congr 1
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases edge : (graph z s).Adj v w
  · have hv := graph_inside s z _ _ edge
    have hw := graph_inside s z _ _ edge.symm
    rw [if_pos edge,if_pos edge]
    by_cases c : v ∈ S <;> by_cases d : w ∈ S <;> norm_num [sel,hv,hw,c,d]
  rw [if_neg edge,if_neg edge]

lemma short_side (sample : InternalSample a s k z) (conn : G.Connected) (reg : Regular G d)
    (room : 2680/p ≤ μ*d/100000)
    (sub : S ⊆ U)
    (cheap : Paper.price (graph z s.sides) (sel S) < 32*k) :
    (S.card:ℝ) ≤ 13400/p ∨ ((U \ S).card:ℝ) ≤ 13400/p := by
  obtain ⟨y,e,h,_,up⟩ := s.inspect _ (sel_binary S)
  have le := (price_low sample h up).trans_lt ((div_lt_iff₀ sample.pos).mpr cheap)
  have cost : e ≤ 40 := by
    linarith only [le,h.nonneg,mul_le_mul_of_nonneg_right sample.small h.nonneg]
  let F := Extension.extend U (sel S) y
  have bound : P.energy F ≤ 2680/p := h.global_bounds.1.trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right cost s.pos.le)
      (by norm_num : (0:ℝ) ≤ 67)).trans_eq (by ring))
  obtain ⟨c,bit,size,_⟩ := sm.smallCut conn reg
    (extend_binary (y := y) (U := U) (sel_binary S)) (bound.trans room)
  have small (T : Finset V) (mem : ∀ v ∈ T, F v ≠ c) : (T.card:ℝ) ≤ 13400/p := by
    have contain : T ⊆ univ.filter (fun v => F v ≠ c) :=
      fun v hv => mem_filter.mpr ⟨mem_univ _,mem v hv⟩
    exact (Nat.cast_le.mpr (card_le_card contain)).trans (size.trans
      ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)))
  rcases bit with rfl|rfl
  · exact Or.inl (small S (fun v hv => by simp [F,Extension.extend,sub hv,sel,hv]))
  refine Or.inr (small _ ?_)
  intro v hv
  obtain ⟨l,r⟩ := mem_sdiff.mp hv
  simp [F,Extension.extend,l,sel,r]

theorem tree_cut (sample : InternalSample a s k z) (conn : G.Connected)
    (reg : Regular G d) (room : 2680/p ≤ μ*d/100000)
    (qs : q ≤ 1/100) (qn : 0 ≤ q) (size : 2*(13400/p) < M*q^4*p)
    (rows : ∀ v ∈ U, |P.mass v U-p| ≤ q*p)
    (sparse : Small.Sparse P U p q M)
    (sub : S ⊆ U) (left : 64 ≤ S.card) (right : 64 ≤ (U \ S).card) :
    32*k ≤ Paper.price (graph z s.sides) (sel S) := by
  have cover (T : Finset V) (inU : T ⊆ U) (many : 64 ≤ T.card)
      (few : (T.card:ℝ) ≤ 13400/p) :
      32*k ≤ Paper.price (graph z s.sides) (sel T) := by
    have b := sparse T inU (by linarith only [few,size])
    have low (v) (hv : v ∈ T) : p*(1-q) ≤ P.mass v U :=
      by linarith only [(abs_le.mp (rows v (inU hv))).1]
    rw [← le_div_iff₀ sample.pos]
    refine le_trans ?_ (boundary sample inU low b qn)
    have p1 : 1/2 ≤ 1-15265*quarter k-18*q :=
      by linarith only [qs,sample.small]
    have p2 : (64:ℝ) ≤ T.card := by exact_mod_cast many
    exact le_trans (by norm_num : (32:ℝ) ≤ 1/2*64)
      (mul_le_mul p1 p2 (by norm_num) (by linarith only [p1]))
  by_contra! cheap
  rcases short_side sample conn reg room sub cheap with a|b
  · exact (not_le_of_gt cheap) (cover S sub left a)
  have h := cover (U \ S) sdiff_subset right b
  rw [flip_cut] at h
  exact (not_le_of_gt cheap) h

end VTHam.Layers.Incidence
end
end

