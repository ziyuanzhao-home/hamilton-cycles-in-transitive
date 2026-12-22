/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Patterns
import VTCommon.Probability
import VTCommon.Edges
import VTCommon.Carry
import VTCommon.Six
import VTCommon.Cuts

section

/-! Pattern costs, additive observations, and an application to independent coins. -/

noncomputable section
open Finset Real
open scoped Classical
open VT73.Simplified VT73.Selection VT73.Sample
open VT73.Eight.Pattern VT73.Eight.Pattern.Model

namespace VT73.Eight.Pattern.Model
variable {I : Type} [Fintype I] (D : Model I)
  {T : Type*} {Q : T → Type*}

def failure (f : (∀ t, Q t) → I → ℝ → ℝ) (α : ℝ)
    (u : I → ℝ) (x : ∀ t, Q t) := α * (D.Q u - 1) ≤ tested (f x) u

/-- Only the coordinates needed at nonzero positions can affect the score. -/
lemma failure_depends (f : (∀ t, Q t) → I → ℝ → ℝ) (vars : I → Finset T)
    (zero : ∀ x i, f x i 0 = 0) (reads : ∀ i a, Reads (vars i) (fun x => f x i a))
    (α : ℝ) (u : I → ℝ) :
    Depends ((support u).biUnion vars) (D.failure f α u) := by
  intro x y agree
  have eq (i) : f x i (u i) = f y i (u i) := by
    by_cases h : u i = 0
    · rw [h,zero,zero]
    apply reads i (u i)
    intro t ht
    exact agree t (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,ht⟩)
  simp only [failure,tested,eq]

end VT73.Eight.Pattern.Model

namespace VT73.Nine

variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B : ℝ}

omit [Fintype T] in
/-- Every charged trial can be assigned to at least one nonzero position.
Counting a shared trial at all of them gives an upper bound. -/
lemma support_penalty (vars : I → Finset T) {u : I → ℝ} (tri : ∀ i, ternary (u i))
    (hn : ∀ t, 0 ≤ η t) (inc : ∀ i, 2 * (∑ t ∈ vars i, η t) ≤ P.μ i) :
    2 * (∑ t ∈ (support u).biUnion vars, η t) ≤ P.weight u := by
  let U := (support u).biUnion vars
  have count : (∑ t ∈ U, η t) ≤ ∑ i ∈ support u, ∑ t ∈ vars i, η t := by
    calc
      _ ≤ ∑ t ∈ U, ∑ i ∈ support u, if t ∈ vars i then η t else 0 := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
        have hh (j) (_ : j ∈ support u) : 0 ≤ if t ∈ vars j then η t else 0 :=
          ite_nonneg (hn t) le_rfl
        simpa only [h,ite_true] using single_le_sum hh hi
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun t ht => (mem_filter.mp ht).2)
          fun t _ _ => hn t
  refine (mul_le_mul_of_nonneg_left count (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum, Pairs.weight]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (support u))
    (fun i _ _ => mul_nonneg (P.nn i) (sq_nonneg _)))
  refine sum_le_sum fun i hi => ?_
  have nz : u i ≠ 0 := (mem_filter.mp hi).2
  have eq : u i^2 = 1 := by
    rcases tri i with h|h|h
    · norm_num [h]
    · exact (nz h).elim
    · norm_num [h]
  rw [eq,mul_one]
  exact inc i

structure Test (Q : T → Type) (I : Type) where
  Z : Tests Q I
  ell : I → ℝ
  nn : ∀ i, 0 ≤ ell i
  sel : (∀ t, Q t) → Finset I
  check : I → Finset T
  knows : ∀ i, Depends (check i) (fun x => i ∈ sel x)
  separate : ∀ i j, Disjoint (Z.use i) (check j)
namespace Test
variable (Z : Test Q I)
def trials (i : I) := Z.Z.use i ∪ Z.check i
def used (u : I → ℝ) := (support u).biUnion Z.trials
def positions (t : T) := univ.filter fun i => t ∈ Z.trials i
def piece (p : (t : T) → Q t → ℝ) (ψ : ℝ → ℝ) (x : ∀ t, Q t) (i : I) (a : ℝ) :=
  if i ∈ Z.sel x then Z.ell i * ψ a * (Z.Z.obs i x - E p (Z.Z.obs i)) else 0
def coeff (ψ : ℝ → ℝ) (u : I → ℝ) (J : Finset I) (i : I) :=
  if i ∈ J then Z.ell i * ψ (u i) else 0

lemma err (p : (t : T) → Q t → ℝ) (ψ : ℝ → ℝ) (u : I → ℝ) (x : ∀ t, Q t) :
    Z.Z.err p (Z.coeff ψ u (Z.sel x)) x = ∑ i, Z.piece p ψ x i (u i) := by
  rw [Tests.err_eq]
  exact sum_congr rfl fun i _ => by simp only [coeff,piece,ite_mul,zero_mul]

omit [Fintype T] [∀ t, Fintype (Q t)] in
lemma touch {u : I → ℝ} {t} (h : t ∈ Z.used u) :
    ∃ i ∈ Z.positions t, u i ≠ 0 := by
  simp only [used,support,mem_biUnion,mem_filter,mem_univ,true_and] at h
  simpa only [positions,mem_filter,mem_univ,true_and,and_comm] using h

lemma reads (p : (t : T) → Q t → ℝ) {ψ : ℝ → ℝ} (zero : ψ 0 = 0)
    (D : Model I) (α : ℝ) (u) : Depends (Z.used u) (D.failure (Z.piece p ψ) α u) := by
  apply D.failure_depends _ Z.trials
  · intro x i
    simp [piece,zero]
  · intro i a x y agree
    have hsel := Z.knows i x y fun t ht => agree t (mem_union_right _ ht)
    have hobs := Z.Z.reads i x y fun t ht => agree t (mem_union_left _ ht)
    simp only [piece,hsel,hobs]

def price (Λ B : ℝ) (t : T) := ((Z.positions t).card:ℝ) * Λ^(-B)

structure Inputs (p : (t : T) → Q t → ℝ) (η : T → ℝ) (P : Pairs I V) (Λ e : ℝ) : Prop where
  pos : ∀ t, 0 ≤ η t
  load : ∀ t, Z.Z.load Z.ell t ≤ e^2/log Λ
  mean : ∀ i, Z.ell i * E p (Z.Z.obs i) ≤ P.μ i
  incidence : ∀ i, 2 * (∑ t ∈ Z.trials i, η t) ≤ P.μ i
variable {Z : Test Q I} {ψ : ℝ → ℝ} {u : I → ℝ} {D : Model I}

lemma shape (form : ∀ x, |ψ x| = |x|) {x} (tri : ternary x) :
    |ψ x| = x^2 ∧ |ψ x| ≤ 1 := by
  rw [form]
  rcases tri with h|h|h <;> norm_num [h]

lemma Inputs.mass_bound (h : Z.Inputs p η P Λ e)
    (form : ∀ x, |ψ x| = |x|) (tri : ∀ i, ternary (u i)) (J : Finset I) :
    Z.Z.mass p (Z.coeff ψ u J) ≤ P.weight u := by
  let w (i : I) := (Z.ell i * E p (Z.Z.obs i)) * (u i)^2
  have exact_mass : Z.Z.mass p (Z.coeff ψ u J) = ∑ i ∈ J, w i := by
    unfold Tests.mass
    have eq (i : I) :
        |Z.coeff ψ u J i| * E p (Z.Z.obs i) = if i ∈ J then w i else 0 := by
      by_cases hi : i ∈ J
      · simp only [coeff,hi,ite_true,abs_mul,abs_of_nonneg (Z.nn i),(shape form (tri i)).1,w]
        ring
      · simp [coeff,hi]
    simp only [eq,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [exact_mass]
  calc
    _ ≤ ∑ i ∈ J, P.μ i * (u i)^2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.mean i) (sq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun i _ _ => mul_nonneg (P.nn i) (sq_nonneg _))

lemma Inputs.penalty (h : Z.Inputs p η P Λ e) (tri : ∀ i, ternary (u i)) :
    2 * (∑ t ∈ Z.used u, η t) ≤ P.weight u := by
  exact support_penalty Z.trials tri h.pos h.incidence

end Test

structure Rates (Λ e c A B : ℝ) : Prop where
  lp : 0 < Λ
  big : 1 ≤ log Λ
  ep : 0 < e
  cp : 0 < c
  small : c*e ≤ 1
  b : 1 ≤ B
  large : 32 ≤ c^2
  budget : 32*(exponent 33 A + B + 2) ≤ c^2/2

lemma Rates.rare (r : Rates Λ e c A B) {K : ℝ} (two : 2 ≤ K) :
    2*Λ^(-(c^2*K/32)) < 1 := by
  rw [rpow_def_of_pos r.lp, mul_neg, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have big : 2 ≤ c^2*K/32 := by
    have h := mul_le_mul r.large two (by norm_num) (sq_nonneg c)
    linarith only [h]
  have h : 2 ≤ log Λ * (c^2*K/32) := by
    simpa only [one_mul] using mul_le_mul r.big big (by norm_num) (one_pos.trans_le r.big).le
  exact lt_of_lt_of_le (by linarith only [h]) (add_one_le_exp _)

lemma hard_two {D : Model I} {u : I → ℝ} (h : u ∈ D.patterns) : 2 ≤ D.Q u := by
  obtain ⟨tri,nz,_⟩ := (D.member _).mp h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have low := D.low u i
  rcases tri i with e | e | e
  · norm_num [e] at low
    exact low
  · exact (hi e).elim
  · norm_num [e] at low
    exact low

namespace Test
variable (Z : Test Q I)
open VT73.Orientation

def deviation (p : (t : T) → Q t → ℝ) (P : Pairs I V)
    (ψ : ℝ → ℝ) (x : ∀ t, Q t) (F : V → ℝ) :=
  ∑ i ∈ Z.sel x, Z.ell i * (Z.Z.obs i x - E p (Z.Z.obs i)) * ψ (P.grad F i)

lemma deviation_eq (p : (t : T) → Q t → ℝ) (P : Pairs I V) (ψ : ℝ → ℝ)
    (x : ∀ t, Q t) (F : V → ℝ) :
    |Z.deviation p P ψ x F| = tested (Z.piece p ψ x) (P.grad F) := by
  unfold deviation tested piece
  simp only [← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  exact congrArg abs (sum_congr rfl fun _ _ => mul_right_comm _ _ _)

omit [Fintype I] in
lemma ternary_grad (P : Pairs I V) {F} (b : Binary F) (i : I) : ternary (P.grad F i) := by
  unfold ternary Pairs.grad
  rcases b (P.a i) with h|h <;> rcases b (P.b i) with g|g <;> norm_num [h,g]

end Test
end VT73.Nine

namespace VT73.Sample.Draw

variable {X : Type} [Fintype X] {p : X → ℝ}

def Valid (p : X → ℝ) := ∀ x, 0 ≤ p x ∧ p x ≤ 1
def coin (p : X → ℝ) (j : X) (b : Bool) := if b then p j else 1-p j
def selected (x : X → Bool) := univ.filter fun j => x j = true
def pick (b : Bool) : ℝ := if b then 1 else 0
omit [Fintype X] in
lemma law (hp : Valid p) (j : X) : coin p j ∈ laws Bool := by
  constructor
  · intro b
    cases b
    · exact sub_nonneg.mpr (hp j).2
    · exact (hp j).1
  · rw [Fintype.sum_bool]
    simp [coin]

lemma product_E (p : X → ℝ) (v : X → Bool → ℝ) :
    E (coin p) (fun x => ∏ j, v j (x j)) =
      ∏ j, (p j*v j true + (1-p j)*v j false) := by
  unfold E joint
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => coin p i b * v i b)]
  simp [coin]

lemma pick_E (p : X → ℝ) (j : X) :
    E (coin p) (fun x => pick (x j)) = p j := by
  let v := fun i b => if j = i then pick b else 1
  have h (x : X → Bool) : ∏ i, v i (x i) = pick (x j) := by
    exact Fintype.prod_ite_eq j (fun i => pick (x i))
  have e := product_E p v
  simp only [h] at e
  rw [e, prod_eq_single_of_mem j (mem_univ _)]
  · simp [v,pick]
  · intro i _ hi
    simp [v,Ne.symm hi]

end VT73.Sample.Draw

namespace VT73.Nine.Interface

open VT73.Orientation

variable {I V : Type} [Fintype I] [Fintype V] {η : I → ℝ} {Λ e k : ℝ}
def draw (w : I → ℝ) (k : ℝ) := Draw.coin (fun i => k*w i)
def kept (x : I → Bool) (i : I) := Draw.pick (x i)
omit [Fintype I] in
lemma is_binary (x : I → Bool) : Binary (kept x) := by
  intro i
  unfold kept Draw.pick
  cases x i <;> simp

def experiment (I : Type) [Fintype I] (k : ℝ) (kp : 0 < k) :
    Test (fun _ : I => Bool) I where
  Z := {
    use := fun i => {i}
    obs := fun i x => kept x i
    binary := fun i x => is_binary x i
    reads := fun i x y h => congrArg Draw.pick (h i (mem_singleton_self _))
  }
  ell := fun _ => 1/k
  nn := fun _ => one_div_nonneg.mpr kp.le
  sel := fun _ => univ
  check := fun _ => ∅
  knows := fun _ _ _ _ => Iff.rfl
  separate := by simp

lemma observation (kp : 0 < k) (w : I → ℝ) (i : I) :
    E (draw w k) ((experiment I k kp).Z.obs i) = k*w i := by
  exact Draw.pick_E (fun i => k*w i) i

private lemma singleton_trial (i : I) :
    (univ.filter fun j => i = j) = ({i} : Finset I) := by
  ext j
  simp [eq_comm]

lemma trial_price (kp : 0 < k) (Λ B : ℝ) (i : I) :
    (experiment I k kp).price Λ B i = Λ^(-B) := by
  simp [experiment,Test.price,Test.positions,Test.trials,singleton_trial]

lemma trial_inputs (P : Pairs I V) (kp : 0 < k) (en : ∀ i, 0 ≤ η i)
    (light : ∀ i, 2*η i ≤ P.μ i) (scale : 1/k ≤ e^2/log Λ) :
    (experiment I k kp).Inputs (draw P.μ k) η P Λ e := by
  refine ⟨en,?_,?_,?_⟩
  · intro i
    simpa [Tests.load,experiment,abs_of_pos kp,singleton_trial] using scale
  · intro i
    rw [observation]
    change (1/k) * (k*P.μ i) ≤ P.μ i
    exact le_of_eq (by field_simp)
  · intro i
    simpa [Test.trials,experiment] using light i

lemma trial_scale (lp : 0 < log Λ) (kp : 0 < k) :
    1/k ≤ (√(log Λ/k))^2/log Λ := by
  rw [sq_sqrt (div_pos lp kp).le]
  exact le_of_eq (by field_simp)

end VT73.Nine.Interface
end

end

section

noncomputable section
open scoped Classical
open Finset SimpleGraph

namespace VT73
open Orientation
namespace Ten.Returns

def Kernel.bit {V : Type} (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0

theorem bit_energy {V : Type} [Fintype V] (R : Weight V) (F : Finset V) :
    R.energy (Kernel.bit F) ≤ F.card := by
  let p := Ten.Layers.sel F
  have bin : Binary p := Ten.Layers.sel_binary F
  have tot : (∑ x, p x) = (F.card:ℝ) := by
    simpa [p] using Ten.Layers.sum_sel F (fun _ => 1)
  have b := Weight.unit_of_binary bin
  have q := R.avg_unit b
  have h : 2 * R.energy p ≤ ∑ x, (p x + R.avg p x) := by
    rw [← R.gap_binary bin]
    apply sum_le_sum
    intro x _
    have u := abs_sub (p x) (R.avg p x)
    rwa [abs_of_nonneg (b x).1, abs_of_nonneg (q x).1] at u
  rw [sum_add_distrib, R.avg_total, tot] at h
  change R.energy p ≤ _
  linarith only [h]
end Ten.Returns

namespace Ten.Layers

lemma tv_binary {U I : Type} [Fintype I] (J : Orientation U I) (w : I → ℝ)
    {f : U → ℝ} (hf : Binary f) : J.tv w f = J.energy w f := by
  simp only [Orientation.tv,Orientation.energy,Orientation.grad,binary_sq hf,gap]

end Ten.Layers
namespace Nine.Colors
open Eight.Pattern
abbrev Groups (m : ℕ) := Fin m × Fin m
variable {m : ℕ} {V : Type} [Fintype V] {I : Groups m → Type} [∀ k, Fintype (I k)]
  (P : (k : Groups m) → Pairs (I k) V)

def Colored (color : V → Fin m) :=
  ∀ k i, color ((P k).a i) = k.1 ∧ color ((P k).b i) = k.2

lemma incidence {color : V → Fin m} (matchEnds : Colored P color) (x : V) :
    (univ.filter fun k => x ∈ Cost.ends (P k)).card ≤ 2*m := by
  let U : Finset (Fin m) := univ
  let a (i : Fin m) : Groups m := (color x, i)
  let b (i : Fin m) : Groups m := (i, color x)
  have sub : (univ.filter fun k => x ∈ Cost.ends (P k)) ⊆ U.image a ∪ U.image b := by
    intro k hk
    obtain ⟨i,j⟩ := k
    rcases mem_union.mp (mem_filter.mp hk).2 with l|r
    · obtain ⟨v,_,eq⟩ := mem_image.mp l
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,Prod.ext
        ((congrArg color eq.symm).trans (matchEnds (i,j) v).1) rfl⟩)
    · obtain ⟨v,_,eq⟩ := mem_image.mp r
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,Prod.ext rfl
        ((congrArg color eq.symm).trans (matchEnds (i,j) v).2)⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  simpa [U,two_mul] using Nat.add_le_add (card_image_le (s := U) (f := a))
    (card_image_le (s := U) (f := b))

def norm (τ : ℝ) (m : ℕ) := (m:ℝ)^2 * τ
def walkCost (ω : (k : Groups m) → I k → ℝ) (F : V → ℝ) :=
  ∑ k, ∑ i, ω k i * |(P k).grad F i|

lemma sum_mu {τ : ℝ} {ω : (k : Groups m) → I k → ℝ}
    (weights : ∀ k i, (P k).μ i = norm τ m * ω k i) {F : V → ℝ} (bin : Binary F) :
    (∑ k, (P k).weight ((P k).grad F)) = norm τ m * walkCost P ω F := by
  simp only [Pairs.weight,Pairs.grad,walkCost,mul_sum,weights,mul_assoc,
    Ten.Layers.binary_sq bin,Ten.Layers.gap]
end Nine.Colors
end VT73

namespace VT73.Ten.Layers
open Shuffle VT73.Sample
variable {I V C : Type}
abbrev Paint (I : Type) (C : Type) := Draw (fun _ : I => C)
def dye (key : V → I) (base : C) (s : Paint I C) (x : V) := s (key x) base

def tint (key : V → I) (base a : C) :
    Tests (fun _ : I => Equiv.Perm C) V where
  use x := {key x}
  obs x t := sel {a} (dye key base t x)
  binary x t := sel_binary _ _
  reads x s t h := congrArg (fun p : Equiv.Perm C => sel {a} (p base))
    (h (key x) (mem_singleton_self _))

variable [Fintype V] [Fintype I] [Fintype C]
def Coloring (R : Weight V) (key : V → I) (g : I → C) :=
  ∀ x a, (∑ y, if g (key y) = a then R.w x y else 0) ≤ 2 / (Fintype.card C:ℝ)

lemma tint_mean (R : Weight V) (key : V → I) (base a : C) (x : V) :
    E (law (fun _ : I => C)) ((tint key base a).total (R.w x)) = 1 / Fintype.card C := by
  let X : I → Type := fun _ => C
  have per (y : V) : E (law X) ((tint key base a).obs y) = 1 / Fintype.card C := by
    have h := marginal (X := X) (i := key y) base {a}
    rw [fraction, card_singleton, Nat.cast_one] at h
    exact h
  change E (law X) (fun t => ∑ y, R.w x y * (tint key base a).obs y t) = _
  rw [E_sum (law X) univ (fun t y => R.w x y * (tint key base a).obs y t)]
  simp only [E_mul,per,← sum_mul,R.stochastic,one_mul]
end VT73.Ten.Layers

end
end

section

noncomputable section
open Finset Real
open scoped Classical
namespace VT73.Eight.Pattern.Model
open VT73.Selection VT73.Simplified
variable {I : Type} [Fintype I] (D : Model I)
variable {T : Type*} [Fintype T] {Q : T → Type*} [∀ t, Fintype (Q t)]
  {p : (t : T) → Q t → ℝ} {L A B c : ℝ}

theorem trial_sum (hp : ∀ t, p t ∈ laws (Q t)) (η : T → ℝ)
    (bad : (I → ℝ) → (∀ t, Q t) → Prop) (uses : (I → ℝ) → Finset T)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (b : 1 ≤ B) (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c)
    (penalty : ∀ u ∈ D.patterns, 2 * (∑ t ∈ uses u, η t) ≤ D.Q u)
    (tail : ∀ u ∈ D.patterns, prob p (bad u) ≤ 2 * L^(-(c*D.Q u/16)))
    (t : T) (S : Finset I)
    (touch : ∀ u ∈ D.patterns, t ∈ uses u → ∃ i ∈ S, u i ≠ 0) :
    (∑ u : D.patterns, if t ∈ uses u then
      prob p (bad u) * exp (2 * ∑ j ∈ uses u, η j) else 0) ≤ S.card * L^(-B) := by
  let w (u : I → ℝ) := if t ∈ uses u then
    prob p (bad u) * exp (2 * ∑ j ∈ uses u, η j) else 0
  have bound (u : I → ℝ) (hu : u ∈ D.patterns) :
      w u ≤ 2 * L^(-(c*D.Q u/16)) * exp (D.Q u) := by
    have hn := prob_nn p hp (bad u)
    have hn' := hn.trans (tail u hu)
    by_cases a : t ∈ uses u
    · exact (if_pos a).le.trans (mul_le_mul (tail u hu)
        (exp_le_exp.mpr (penalty u hu)) (exp_pos _).le hn')
    exact (if_neg a).le.trans (mul_nonneg hn' (exp_pos _).le)
  refine (sum_attach D.patterns w).le.trans (D.incident_total S w lp large floor b cp budget ?_ ?_ bound)
  · intro u _
    exact ite_nonneg (mul_nonneg (prob_nn p hp (bad u)) (exp_pos _).le) le_rfl
  intro u hu hw
  apply touch u hu
  by_contra no
  simp only [w,if_neg no,lt_self_iff_false] at hw

end VT73.Eight.Pattern.Model

end
end

section

/-! # The graph of a choice of arcs -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace VT73.Ten.Layers
open VT73.Orientation VT73.Nine.Interface

variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V} {σ : V → ℝ}
  (x : ↥(arcs R S σ) → Bool)

def oriented (u v : V) := if h : (u,v) ∈ arcs R S σ then kept x ⟨(u,v),h⟩ else 0
def entry (u v : V) := oriented x u v + oriented x v u

lemma reverse_absent (s : Sides R σ) {u v : V} (e : (u,v) ∈ arcs R S σ) :
    (v,u) ∉ arcs R S σ := by
  intro h
  have a := (arc_data (R := R) (S := S) (σ := σ) ⟨(u,v),e⟩).2
  have b := (arc_data (R := R) (S := S) (σ := σ) ⟨(v,u),h⟩).2
  have q : (1:ℝ) = -1 := a.1.symm.trans ((s.opposite u v a.2).trans (congrArg Neg.neg b.1))
  norm_num at q

lemma entry_bits (s : Sides R σ) (u v : V) :
    entry x u v = 0 ∨ entry x u v = 1 := by
  have bits (a b : V) : oriented x a b = 0 ∨ oriented x a b = 1 := by
    unfold oriented
    split
    · exact is_binary x _
    · exact .inl rfl
  unfold entry
  by_cases h : (u,v) ∈ arcs R S σ
  · rw [show oriented x v u = 0 from dite_eq_right (reverse_absent s h),add_zero]
    exact bits u v
  rw [show oriented x u v = 0 from dite_eq_right h,zero_add]
  exact bits v u

def graph (s : Sides R σ) : SimpleGraph V where
  Adj u v := entry x u v = 1
  symm := ⟨fun u v h => (add_comm (oriented x v u) (oriented x u v)).trans h⟩
  loopless := ⟨fun u h => by
    have absent : (u,u) ∉ arcs R S σ := fun e => reverse_absent s e e
    simp [entry,oriented,absent] at h⟩

lemma oriented_sum (z : V → V → ℝ) :
    (∑ u, ∑ v, oriented x u v*z u v) =
      ∑ i : ↥(arcs R S σ), kept x i * z i.val.1 i.val.2 := by
  let val (e : V × V) := oriented x e.1 e.2 * z e.1 e.2
  have support : ∑ e, val e = ∑ e ∈ arcs R S σ, val e := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro e _ he
    simp [val,oriented,he]
  calc
    _ = ∑ e, val e := (Fintype.sum_prod_type val).symm
    _ = ∑ i : ↥(arcs R S σ), val i.val := support.trans (sum_attach _ val).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp [val,oriented,i.property]

lemma edgeCost_eq (s : Sides R σ) (f : V → ℝ) :
    edgeCost (graph x s) f = 2*(ori R S σ).tv (kept x) (restrict S f) := by
  let a (u v : V) := oriented x u v * gap f u v
  have term (u v : V) : (if (graph x s).Adj u v then gap f u v else 0) =
      a u v + a v u := by
    have q : a u v + a v u = entry x u v * gap f u v := by
      dsimp [a,entry]
      rw [gap_swap f v u,add_mul]
    rw [q]
    change (if entry x u v = 1 then _ else _) = _
    rcases entry_bits x s u v with h | h <;> simp [h]
  have tot : (∑ u, ∑ v, a u v) = (ori R S σ).tv (kept x) (restrict S f) :=
    oriented_sum x (gap f)
  simp only [edgeCost,term,sum_add_distrib]
  rw [sum_comm (f := fun u v => a v u),tot,two_mul]

end VT73.Ten.Layers

end
end
