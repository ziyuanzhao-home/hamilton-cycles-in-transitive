/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Kernel

section

/-! # Quadratic forms and irreducible ternary words -/
noncomputable section
open Finset Real
open scoped Classical

namespace VT73

lemma inverse_sq_sum (t : ℕ) : ∑ j ∈ range t, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  suffices h : ∑ j ∈ range t, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / (t+1 : ℝ) by
    exact h.trans (sub_le_self _ (by positivity))
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    have h : 0 ≤ (n : ℝ) := by positivity
    field_simp
    nlinarith

namespace Eight.Pattern
variable {I : Type} [Fintype I]

def size (x : I → ℝ) := ∑ i, x i ^ 2

lemma size_nn (x : I → ℝ) : 0 ≤ size x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma size_ge (x : I → ℝ) (i : I) : x i ^ 2 ≤ size x :=
  single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

structure Model (I : Type) [Fintype I] where
  Q : QuadraticForm ℝ (I → ℝ)
  root : I
  C : ℝ
  δ : ℝ
  K : ℝ
  big : 1 ≤ C
  pos : 0 < δ
  small : δ ≤ 1
  two : 2 ≤ K
  low : ∀ x i, 2 * x i ^ 2 ≤ Q x
  bot : ∀ x, δ * size x ≤ Q x
  top : ∀ x, Q x ≤ C * size x

namespace Model
variable (D : Model I)

lemma cp : 0 < D.C := lt_of_lt_of_le zero_lt_one D.big
lemma kp : 0 < D.K := lt_of_lt_of_le (by norm_num) D.two
lemma nn (x : I → ℝ) : 0 ≤ D.Q x :=
  (mul_nonneg D.pos.le (size_nn x)).trans (D.bot x)

def γ := D.δ / (256*D.C^2)
def base := D.δ * D.γ^2
def rate := 18 - 2*log D.base
def exponent (C A : ℝ) := 19+4*log 256+8*log C+6*A

def part (u : I → ℝ) (S : Finset I) (i : I) := if i ∈ S then u i else 0
def live (u : I → ℝ) (S : Finset I) := ∃ i ∈ S, u i ≠ 0
inductive Pieces (D : Model I) (u : I → ℝ) : Finset I → ℕ → ℝ → Prop where
  | one {S : Finset I} : live u S → Pieces D u S 0 (D.Q (part u S))
  | join {S T : Finset I} {n m : ℕ} {x y : ℝ} : Disjoint S T →
      Pieces D u S n x → Pieces D u T m y → Pieces D u (S ∪ T) (n+m+1) (x+y)
def Hard (D : Model I) (u : I → ℝ) :=
  ∀ (r : ℕ) (q : ℝ), Pieces D u univ r q → (r:ℝ) ≤ q - D.Q u

def support (u : I → ℝ) := univ.filter fun i => u i ≠ 0
def tested (f : I → ℝ → ℝ) (u : I → ℝ) := |∑ i, f i (u i)|
end Model

def ternary (x : ℝ) := x = -1 ∨ x = 0 ∨ x = 1

namespace Model
structure Accepted (D : Model I) (u : I → ℝ) : Prop where
  tri : ∀ i, ternary (u i)
  root : u D.root ≠ 0
  energy : D.Q u ≤ D.K
  hard : D.Hard u

def alphabet : Finset ℝ := {-1,0,1}

def patterns (D : Model I) : Finset (I → ℝ) :=
  (Fintype.piFinset (fun _ : I => alphabet)).filter (fun u => u ≠ 0 ∧ D.Hard u)

lemma member (D : Model I) (u) : u ∈ D.patterns ↔ (∀ i, ternary (u i)) ∧ u ≠ 0 ∧ D.Hard u := by
  simp [patterns, Fintype.mem_piFinset, alphabet, ternary]

lemma part_all (u : I → ℝ) : part u univ = u := by ext; simp [part]

variable {D : Model I} {u : I → ℝ} {S T : Finset I} {n : ℕ} {q : ℝ}

lemma Pieces.nonzero (p : D.Pieces u S n q) : live u S := by
  induction p with
  | one h => exact h
  | join _ _ _ left _ =>
    obtain ⟨i, hi, nz⟩ := left
    exact ⟨i, mem_union_left _ hi, nz⟩

lemma smaller (dis : Disjoint S T) (nz : live u T) :
    (support (part u S)).card < (support u).card := by
  apply card_lt_card
  obtain ⟨j, hj, ne⟩ := nz
  constructor
  · intro i hi
    simp [support, part] at hi ⊢
    exact hi.2
  · intro h
    have hj' := h (show j ∈ support u by simp [support, ne])
    simp [support, part, disjoint_left.mp dis.symm hj] at hj'

lemma subadd (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0) (u : I → ℝ)
    (h : Disjoint S T) :
    tested f (part u (S ∪ T)) ≤ tested f (part u S) + tested f (part u T) := by
  unfold tested
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [part, hi, disjoint_left.mp h hi, zero]
  · simp [part, hi, zero]

lemma Pieces.charge (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0) (A : ℝ)
    (p : D.Pieces u S n q)
    (each : ∀ T ⊆ S, live u T → tested f (part u T) ≤ A*(D.Q (part u T)-1)) :
    tested f (part u S) ≤ A*(q-((n:ℝ)+1)) := by
  induction p with
  | one nz => simpa using each _ (Subset.refl _) nz
  | join dis _ _ left right =>
    replace left := left fun U sub => each U (sub.trans subset_union_left)
    replace right := right fun U sub => each U (sub.trans subset_union_right)
    refine (subadd f zero u dis).trans ((add_le_add left right).trans (le_of_eq ?_))
    push_cast
    ring

lemma Pieces.break_cost (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0) (A : ℝ)
    (p : D.Pieces u S n q) (cheap : q - D.Q (part u S) < n)
    (step : ∀ U, (support (part u U)).card < (support u).card → live u U →
      tested f (part u U) ≤ A*(D.Q (part u U)-1)) :
    tested f (part u S) ≤ A*(q-((n:ℝ)+1)) := by
  cases p with
  | one => simp at cheap
  | join dis l r =>
    have hl := l.charge f zero A fun U sub => step U (smaller (dis.mono_left sub) r.nonzero)
    have hr := r.charge f zero A fun U sub => step U (smaller (dis.symm.mono_left sub) l.nonzero)
    refine (subadd f zero u dis).trans ((add_le_add hl hr).trans (le_of_eq ?_))
    push_cast
    ring

theorem split_test (D : Model I) (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0)
    (A : ℝ) (nn : 0 ≤ A)
    (test : ∀ u, (∀ i, ternary (u i)) → u ≠ 0 → D.Hard u → tested f u ≤ A*(D.Q u-1))
    (u : I → ℝ) (tri : ∀ i, ternary (u i)) (nz : u ≠ 0) :
    tested f u ≤ A*(D.Q u-1) := by
  by_cases hard : D.Hard u
  · exact test u tri nz hard
  unfold Hard at hard
  push Not at hard
  obtain ⟨r,q,p,lt⟩ := hard
  have h := p.break_cost f zero A (by rwa [part_all]) (by
    intro U decrease liveU
    have hu : part u U ≠ 0 := by
      obtain ⟨i,hi,ne⟩ := liveU
      intro eq
      exact ne (by simpa [part,hi] using congrFun eq i)
    exact split_test D f zero A nn test (part u U)
      (fun i => by unfold part; split; exact tri i; exact Or.inr (Or.inl rfl)) hu)
  rw [part_all] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) nn)
termination_by (support u).card
end Model

variable {V : Type} [Fintype V]
structure Pairs (I V : Type) [Fintype V] where
  W : Weight V
  a : I → V
  b : I → V
  μ : I → ℝ
  τ : ℝ
  pos : 0 < τ
  nn : ∀ i, 0 ≤ μ i
  small : ∀ i, μ i ≤ 1

namespace Pairs
variable (P : Pairs I V)
def grad (v : V → ℝ) (i : I) := v (P.a i) - v (P.b i)
def weight (u : I → ℝ) := ∑ i, P.μ i * u i ^ 2
lemma weight_nn (u) : 0 ≤ P.weight u :=
  sum_nonneg fun i _ => mul_nonneg (P.nn i) (sq_nonneg _)

abbrev Input (I V : Type) := (I → ℝ) × (V → ℝ)
def word (i : I) : Input I V →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)
def label (x : V) : Input I V →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp (LinearMap.snd ℝ _ _)
def squared {X : Type} [AddCommGroup X] [Module ℝ X] (f : X →ₗ[ℝ] ℝ) :=
  QuadraticMap.linMulLin f f

lemma weight_le (u) : P.weight u ≤ size u :=
  sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (P.small i)

lemma weight_lower {δ : ℝ} (low : ∀ i, δ ≤ P.μ i) (u) : δ * size u ≤ P.weight u := by
  unfold size
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (low i) (sq_nonneg _)
end Pairs
end Eight.Pattern

namespace Nine.Cost
open Eight.Pattern
variable {I V : Type} [Fintype I] [Fintype V] (P : Pairs I V)
def ends := (univ.image P.a) ∪ (univ.image P.b)
def residual (v : V → ℝ) := ∑ x ∈ ends P, (v x - P.W.avg v x)^2

lemma four (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (c-d), sq_nonneg (a+b-c-d)]

lemma both (v : V → ℝ) (i) (h : P.a i ≠ P.b i) :
    (v (P.a i)-P.W.avg v (P.a i))^2+(v (P.b i)-P.W.avg v (P.b i))^2 ≤ residual P v := by
  have sub : ({P.a i, P.b i} : Finset V) ⊆ ends P := by
    apply insert_subset_iff.mpr
    exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
      singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))⟩
  have e := sum_le_sum_of_subset_of_nonneg (f := fun x => (v x - P.W.avg v x)^2)
    sub (fun _ _ _ => sq_nonneg _)
  simpa [h, residual] using e
end Nine.Cost
end VT73

end
end

section

/-! # Linear elimination and the energy increment of an observation -/

noncomputable section
open Finset Real
open scoped Classical
namespace VT73.Eight.Pattern

variable {I X : Type} [AddCommGroup X] [Module ℝ X]

lemma line_formula (Q : QuadraticForm ℝ X) (x d : X) (t : ℝ) :
    Q (x + t • d) = Q x + t*Q.polarBilin x d + t^2*Q d := by
  rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply Q, Q.map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

lemma eliminate_one (Q : QuadraticForm ℝ X) (nn : ∀ x, 0 ≤ Q x) (d : X) :
    ∃ P : X →ₗ[ℝ] X, (∀ x, ∃ t : ℝ, P x = x + t • d) ∧
      ∀ x (t : ℝ), Q (P x) ≤ Q (x + t • d) := by
  by_cases h : Q d = 0
  · refine ⟨LinearMap.id, fun x => ⟨0, by simp⟩, ?_⟩
    intro x t
    have hz : Q.polarBilin x d = 0 := by
      by_contra hn
      have hh := nn (x + (-(Q x + 1) / Q.polarBilin x d) • d)
      rw [line_formula, div_mul_cancel₀ _ hn, h] at hh
      linarith
    rw [line_formula, hz, h, LinearMap.id_apply]
    simp
  let b : X →ₗ[ℝ] ℝ := (-(2*Q d)⁻¹) • Q.polarBilin.flip d
  refine ⟨LinearMap.id + b.smulRight d, fun x => ⟨b x, rfl⟩, ?_⟩
  intro x t
  change Q (x + b x • d) ≤ Q (x + t • d)
  have hb : Q.polarBilin x d + 2*Q d*b x = 0 := by
    simp only [b, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
    field_simp
    ring
  rw [line_formula, line_formula]
  nlinarith only [show (t - b x) * (Q.polarBilin x d + 2 * Q d * b x) = 0 by rw [hb,mul_zero],
    mul_nonneg (nn d) (sq_nonneg (t-b x))]

/-- The stronger support assertion allows the observation map to be the identity. -/
theorem eliminate_supported (L : (I → ℝ) →ₗ[ℝ] X) (S : Finset I)
    (Q : QuadraticForm ℝ X) (nn : ∀ x, 0 ≤ Q x) :
    ∃ P : X →ₗ[ℝ] X, (∀ x, ∃ v, (∀ i ∉ S, v i = 0) ∧ P x = x + L v) ∧
      ∀ x v, (∀ i ∉ S, v i = 0) → Q (P x) ≤ Q (x + L v) := by
  induction S using Finset.induction_on generalizing Q with
  | empty =>
    refine ⟨LinearMap.id, fun x => ⟨0, fun _ _ => rfl, by simp⟩, ?_⟩
    intro x v hv
    have z : v = 0 := funext fun i => hv i (notMem_empty i)
    simp [z]
  | @insert i S _ ih =>
    let e : I → ℝ := Pi.single i 1
    obtain ⟨R, shift, least⟩ := eliminate_one Q nn (L e)
    obtain ⟨P, reach, best⟩ := ih (Q.comp R) (fun x => nn (R x))
    refine ⟨R.comp P, ?_, ?_⟩
    · intro x
      obtain ⟨u, hu, eu⟩ := reach x
      obtain ⟨t, ht⟩ := shift (P x)
      refine ⟨u + t • e, ?_, ?_⟩
      · intro j hj
        simp only [mem_insert, not_or] at hj
        simp [hu j hj.2, e, hj.1]
      · rw [LinearMap.comp_apply, ht, eu, map_add, map_smul, add_assoc]
    · intro x v hv
      let w := v - v i • e
      have hw : ∀ j ∉ S, w j = 0 := by
        intro j hj
        by_cases eq : j = i
        · simp [w, e, eq]
        · simp [w, e, eq, hv j (by simp [eq, hj])]
      refine (best x w hw).trans ((least (x + L w) (v i)).trans (le_of_eq ?_))
      simp only [w, map_sub, map_smul]
      rw [add_assoc, sub_add_cancel]

theorem eliminate_set (L : (I → ℝ) →ₗ[ℝ] X) (S : Finset I)
    (Q : QuadraticForm ℝ X) (nn : ∀ x, 0 ≤ Q x) :
    ∃ P : X →ₗ[ℝ] X, (∀ x, ∃ v, P x = x + L v) ∧
      ∀ x v, (∀ i, i ∉ S → v i = 0) → Q (P x) ≤ Q (x + L v) := by
  obtain ⟨P, h, r⟩ := eliminate_supported L S Q nn
  exact ⟨P, fun x => (h x).imp fun _ hs => hs.2, r⟩

namespace Model
variable [Fintype I] (D : Model I)

def cost (a : ℕ) (x : I → ℝ) : ℝ := D.Q x + a * size x

def regularized (a : ℕ) : QuadraticForm ℝ (I → ℝ) :=
  D.Q + (a:ℝ) • ∑ i, Pairs.squared (LinearMap.proj i)

lemma reg_apply (a : ℕ) (x : I → ℝ) : D.regularized a x = D.cost a x := by
  simp [regularized, cost, Pairs.squared, size, sq]

lemma zero (a : ℕ) : D.cost a 0 = 0 := by rw [← reg_apply]; simp

lemma control (a : ℕ) (x : I → ℝ) (i : I) :
    (1 + (a:ℝ)) * x i ^ 2 ≤ D.cost a x := by
  unfold cost
  rw [add_mul, one_mul]
  exact add_le_add (by linarith [D.low x i, sq_nonneg (x i)])
    (mul_le_mul_of_nonneg_left (size_ge x i) (by positivity))

lemma cost_nn (a : ℕ) (x : I → ℝ) : 0 ≤ D.cost a x :=
  add_nonneg (D.nn x) (mul_nonneg (by positivity) (size_nn x))

lemma quadratic (x y : I → ℝ) (t : ℝ) :
    D.Q (x+t • y) = D.Q x + t*(D.Q (x+y)-D.Q x-D.Q y) + t^2*D.Q y :=
  line_formula D.Q x y t

lemma line (a : ℕ) (x y : I → ℝ) (t : ℝ) :
    D.cost a (x+t • y) = D.cost a x +
    t * (D.cost a (x+y) - D.cost a x - D.cost a y) + t^2 * D.cost a y := by
  simp only [← reg_apply]
  exact line_formula _ _ _ _

def fits (S : Finset I) (u x : I → ℝ) := ∀ i ∈ S, x i = u i

theorem exists_min (a : ℕ) (S : Finset I) (u : I → ℝ) :
    ∃ x, fits S u x ∧ ∀ y, fits S u y → D.cost a x ≤ D.cost a y := by
  obtain ⟨R, reach, best⟩ := eliminate_supported LinearMap.id Sᶜ (D.regularized a)
    (fun x => by rw [reg_apply]; exact D.cost_nn a x)
  refine ⟨R u, ?_, ?_⟩
  · obtain ⟨v, hv, e⟩ := reach u
    intro i hi
    simp [e, hv i (by simp [hi])]
  · intro y hy
    have h := best u (y-u) (by
      intro i hi
      have h : i ∈ S := by simpa using hi
      simp [hy i h])
    rw [LinearMap.id_apply, add_comm, sub_add_cancel, reg_apply, reg_apply] at h
    exact h

def fit (a : ℕ) (S : Finset I) (u : I → ℝ) : I → ℝ :=
  Classical.choose (D.exists_min a S u)

lemma fixed (a : ℕ) (S : Finset I) (u : I → ℝ) : fits S u (D.fit a S u) :=
  (D.exists_min a S u).choose_spec.1

lemma best (a : ℕ) (S : Finset I) (u y : I → ℝ) (h : fits S u y) :
    D.cost a (D.fit a S u) ≤ D.cost a y := (D.exists_min a S u).choose_spec.2 y h

def value (a : ℕ) (S : Finset I) (u : I → ℝ) := D.cost a (D.fit a S u)

lemma rise (a : ℕ) (S : Finset I) (u y : I → ℝ) (h : fits S u y) :
    D.cost a (y-D.fit a S u) = D.cost a y - D.value a S u := by
  let x := D.fit a S u
  let d := y-x
  let b := D.cost a y - D.cost a x - D.cost a d
  have hd := D.cost_nn a d
  have hmin : ∀ t : ℝ, 0 ≤ t*b + t^2*D.cost a d := by
    intro t
    have hfit : fits S u (x+t • d) := by
      intro i hi
      simp [x,d,D.fixed a S u i hi,h i hi]
    have hle : D.cost a x ≤ D.cost a (x+t • d) := D.best a S u _ hfit
    rw [line, show x+d=y by unfold d; rw [add_comm,sub_add_cancel]] at hle
    unfold b
    linarith only [hle]
  have hp : 0 < 1 + D.cost a d := by positivity
  have hl := hmin (-b / (1+D.cost a d))
  field_simp at hl
  have hb : b = 0 := by nlinarith only [hl, sq_nonneg b]
  change D.cost a d = D.cost a y - D.cost a x
  exact (sub_eq_zero.mp hb).symm

lemma drop (a : ℕ) {S T : Finset I} (sub : S ⊆ T) (u : I → ℝ) :
    D.cost a (D.fit a T u - D.fit a S u) = D.value a T u - D.value a S u :=
  D.rise a S u _ fun i hi => D.fixed a T u i (sub hi)

lemma same (a : ℕ) {S : Finset I} {u v : I → ℝ} (eq : fits S u v) :
    D.fit a S u = D.fit a S v := by
  have le := D.best a S v (D.fit a S u) fun i hi => (D.fixed a S u i hi).trans (eq i hi).symm
  have hv := D.rise a S u (D.fit a S v) fun i hi => (D.fixed a S v i hi).trans (eq i hi)
  unfold value at hv
  ext i
  have h := D.control a (D.fit a S v - D.fit a S u) i
  rw [hv, Pi.sub_apply] at h
  nlinarith only [h, le, mul_nonneg (Nat.cast_nonneg (α := ℝ) a)
    (sq_nonneg (D.fit a S v i - D.fit a S u i))]

lemma start (a : ℕ) (u : I → ℝ) : D.fit a ∅ u = 0 := by
  have le := D.best a ∅ u 0 (by simp [fits])
  rw [zero] at le
  ext i
  rw [Pi.zero_apply]
  nlinarith only [le, D.control a (D.fit a ∅ u) i, mul_nonneg (Nat.cast_nonneg (α := ℝ) a)
    (sq_nonneg (D.fit a ∅ u i))]

lemma finish (a : ℕ) (u : I → ℝ) : D.fit a univ u = u :=
  funext fun i => D.fixed a univ u i (mem_univ _)

end Model
end VT73.Eight.Pattern

end
end

section

/-! # Adaptive observations

At step S we ask for the coordinate with maximal score over the unobserved
coordinates. The first query is the root. The cost of a wrong prediction
and the sum of squared scores can both be bounded along a complete run.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace VT73.Eight.Pattern
variable {I : Type} [Fintype I]

def guess (x : ℝ) : ℝ := if x < -(1/2) then -1 else if x ≤ 1/2 then 0 else 1

lemma guess_near (x : ℝ) (h : |x| < 1/2) : guess x = 0 := by
  obtain ⟨l,r⟩ := abs_lt.mp h
  rw [guess, ite_eq_right (not_lt.mpr l.le), ite_eq_left r.le]

lemma guess_far {x y : ℝ} (hy : ternary y) (miss : y ≠ guess x) :
    1/4 ≤ (y-x)^2 := by
  rcases hy with rfl | rfl | rfl <;> unfold guess at miss <;> split_ifs at miss <;>
    first | exact (miss rfl).elim | nlinarith [sq_nonneg (x+1/2), sq_nonneg (x-1/2)]

namespace Model
variable (D : Model I)

def levels := range (⌈2*D.C*D.K⌉₊+1)
lemma level_zero : 0 ∈ D.levels := mem_range.mpr (Nat.succ_pos _)
def score (S : Finset I) (u : I → ℝ) (i : I) :=
  D.levels.sup' ⟨0,D.level_zero⟩ (fun a => |D.fit a S u i| / (1+(a:ℝ)))

lemma dominates (S : Finset I) (u : I → ℝ) (i : I) {a : ℕ} (ha : a ∈ D.levels) :
    |D.fit a S u i| ≤ (1+(a:ℝ))*D.score S u i := by
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0:ℝ) < 1+a)]
  exact le_sup' (fun b => |D.fit b S u i| / (1+(b:ℝ))) ha

lemma score_nn (S : Finset I) (u : I → ℝ) (i : I) : 0 ≤ D.score S u i := by
  simpa using (abs_nonneg _).trans (D.dominates S u i D.level_zero)

lemma realizes (S : Finset I) (u : I → ℝ) (i : I) :
    ∃ a ∈ D.levels, D.score S u i = |D.fit a S u i| / (1+(a:ℝ)) := by
  let value (a : ℕ) := |D.fit a S u i| / (1+(a:ℝ))
  obtain ⟨a,ha,best⟩ := D.levels.exists_max_image value ⟨0,D.level_zero⟩
  refine ⟨a,ha,le_antisymm (Finset.sup'_le _ _ best) ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 1+(a:ℝ)),mul_comm]
  exact D.dominates S u i ha

def pick (S : Finset I) (s : I → ℝ) : I :=
  if S = ∅ then D.root else
    if h : Sᶜ.Nonempty then Classical.choose (Sᶜ.exists_max_image s h) else D.root
def ask (S : Finset I) (u : I → ℝ) := D.pick S (D.score S u)

lemma fresh {S : Finset I} (h : S ≠ univ) (u : I → ℝ) : D.ask S u ∉ S := by
  have ne : Sᶜ.Nonempty := nonempty_iff_ne_empty.mpr (by simpa using h)
  by_cases e : S = ∅
  · simp [e]
  · simp only [ask, pick, ite_eq_right e, dite_eq_left ne]
    exact mem_compl.mp (Sᶜ.exists_max_image (D.score S u) ne).choose_spec.1

lemma largest (S : Finset I) (u : I → ℝ) (i : I) (hi : i ∉ S) :
    D.score S u i ≤ D.score S u (D.ask S u) := by
  by_cases eq : S = ∅
  · subst S
    obtain ⟨a,_,ha⟩ := D.realizes ∅ u i
    rw [ha, start]
    simpa using D.score_nn ∅ u (D.ask ∅ u)
  have mem := mem_compl.mpr hi
  have ne : Sᶜ.Nonempty := ⟨i,mem⟩
  simp only [ask, pick, ite_eq_right eq, dite_eq_left ne]
  exact (Sᶜ.exists_max_image (D.score S u) ne).choose_spec.2 i mem

lemma agree {S : Finset I} {u v : I → ℝ} (eq : fits S u v) :
    D.score S u = D.score S v ∧ D.ask S u = D.ask S v := by
  have sameScore : D.score S u = D.score S v := by
    funext i
    simp only [score, D.same _ eq]
  exact ⟨sameScore, congrArg (D.pick S) sameScore⟩
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

structure Step (D : Model I) (u s : I → ℝ) (M S : Finset I) (i : I) : Prop where
  fresh : i ∉ S
  asked : i = D.ask S u
  scored : s i = D.score S u i
  error : i ∈ M ↔ i ≠ D.root ∧ u i ≠ guess (D.fit 0 S u i)

inductive Run (D : Model I) (u s : I → ℝ) (M : Finset I) :
    Finset I → Finset I → Prop where
  | nil (S : Finset I) : Run D u s M S S
  | cons {S T : Finset I} {i : I} : Step D u s M S i → Run D u s M (insert i S) T → Run D u s M S T

lemma Run.sub (w : Run D u s M S T) : S ⊆ T := by
  induction w with
  | nil => exact Subset.refl _
  | cons _ _ ih => exact (subset_insert _ _).trans ih

lemma Run.change {v : I → ℝ} {L : Finset I} (w : Run D u s M S T)
    (agree : ∀ i ∉ S, v i = s i ∧ (i ∈ L ↔ i ∈ M)) : Run D u v L S T := by
  induction w with
  | nil => exact .nil _
  | cons t _ ih =>
    obtain ⟨hv,hL⟩ := agree _ t.fresh
    exact .cons ⟨t.fresh, t.asked, hv.trans t.scored, hL.trans t.error⟩
      (ih fun j hj => agree j (fun h => hj (mem_insert_of_mem h)))

theorem recorded (D : Model I) (u : I → ℝ) (S : Finset I) :
    ∃ (s : I → ℝ) (M : Finset I), Run D u s M S univ := by
  by_cases h : S = univ
  · subst S
    exact ⟨0,∅,.nil _⟩
  let i := D.ask S u
  have fi : i ∉ S := D.fresh h u
  obtain ⟨s,M,w⟩ := recorded D u (insert i S)
  let v := Function.update s i (D.score S u i)
  let L := univ.filter fun j =>
    if j = i then i ≠ D.root ∧ u i ≠ guess (D.fit 0 S u i) else j ∈ M
  refine ⟨v,L,.cons ⟨fi,rfl,by simp [v],by simp [L]⟩ (w.change ?_)⟩
  intro j hj
  have ne : j ≠ i := fun e => hj (e.symm ▸ mem_insert_self i S)
  simp [L,v,ne]
termination_by Sᶜ.card
decreasing_by
  rw [compl_insert]
  exact card_erase_lt_of_mem (mem_compl.mpr fi)

lemma Run.front (w : Run D u s M S T) (ne : S ≠ T) :
    Step D u s M S (D.ask S u) ∧ Run D u s M (insert (D.ask S u) S) T := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons t w => rw [← t.asked]; exact ⟨t,w⟩

lemma Run.telescope (w : Run D u s M S T) (f : I → ℝ) (g : Finset I → ℝ)
    (step : ∀ S i, Step D u s M S i → f i ≤ g (insert i S) - g S) :
    ∑ i ∈ T \ S, f i ≤ g T - g S := by
  induction w with
  | nil => simp
  | @cons S T i t w ih =>
    have mem : i ∈ T \ S := mem_sdiff.mpr ⟨w.sub (mem_insert_self i S), t.fresh⟩
    rw [sdiff_insert] at ih
    rw [← sum_erase_add _ _ mem]
    linarith only [ih, step S i t]

lemma Run.total (w : Run D u s M ∅ univ) (f : I → ℝ) (g : Finset I → ℝ)
    (step : ∀ S i, Step D u s M S i → f i ≤ g (insert i S) - g S) :
    ∑ i, f i ≤ g univ - g ∅ := by
  simpa using w.telescope f g step

private lemma charge_step (D : Model I) (a : ℕ) (u : I → ℝ) (S : Finset I) (i : I) :
    (2+(a:ℝ))*(u i-D.fit a S u i)^2 ≤
      D.value a (insert i S) u - D.value a S u := by
  let v := D.fit a (insert i S) u - D.fit a S u
  have at_i : v i = u i - D.fit a S u i :=
    congrArg (· - D.fit a S u i) (D.fixed a _ _ i (mem_insert_self _ _))
  calc
    _ = 2*(v i)^2 + a*(v i)^2 := by rw [at_i,add_mul]
    _ ≤ D.cost a v := add_le_add (D.low v i)
      (mul_le_mul_of_nonneg_left (size_ge v i) (Nat.cast_nonneg _))
    _ = _ := D.drop a (subset_insert i S) u

lemma Step.increment (_t : Step D u s M S i) (a : ℕ) :
    (1+(a:ℝ))*(u i-D.fit a S u i)^2 ≤
      D.value a (insert i S) u - D.value a S u :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith : 1+(a:ℝ) ≤ 2+a) (sq_nonneg _))
    (charge_step D a u S i)

private lemma errors_in_run (w : Run D u s M S T) (tri : ∀ i, ternary (u i)) :
    ((T ∩ M).card:ℝ) - (S ∩ M).card ≤ 2*(D.value 0 T u - D.value 0 S u) := by
  induction w with
  | nil => simp
  | @cons S T i step rest ih =>
    have price := charge_step D 0 u S i
    rw [Nat.cast_zero,add_zero] at price
    by_cases m : i ∈ M
    · have insert_eq : insert i S ∩ M = insert i (S ∩ M) := by
        ext j
        by_cases h : j = i <;> simp [h,m]
      have out : i ∉ S ∩ M := fun hi => step.fresh (mem_inter.mp hi).1
      rw [insert_eq,card_insert_of_notMem out,Nat.cast_succ] at ih
      linarith only [ih,price,guess_far (tri i) (step.error.mp m).2]
    · have insert_eq : insert i S ∩ M = S ∩ M := by
        ext j
        by_cases h : j = i <;> simp [h,m]
      rw [insert_eq] at ih
      linarith only [ih,price,sq_nonneg (u i-D.fit 0 S u i)]

lemma Run.mistakes (w : Run D u s M ∅ univ) (tri : ∀ i, ternary (u i)) (low : D.Q u ≤ D.K) :
    (M.card:ℝ) ≤ 2*D.K := by
  have bound := errors_in_run w tri
  simp [value, D.start, D.finish, cost] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left low (by norm_num))

lemma Step.close (t : Step D u s M S i) (m : i ∈ M) (b : s i < 1/2) : u i ≠ 0 := by
  have h : |D.fit 0 S u i| ≤ s i := by simpa [t.scored] using D.dominates S u i D.level_zero
  rw [← guess_near _ (h.trans_lt b)]
  exact (t.error.mp m).2

lemma Step.bounds (t : Step D u s M S i) (a : ℕ) (ha : a ∈ D.levels)
    (j : I) (hj : j ∉ S) : |D.fit a S u j| ≤ (1+(a:ℝ))*s i := by
  rw [t.scored, t.asked]
  exact (D.dominates S u j ha).trans (mul_le_mul_of_nonneg_left
    (D.largest S u j hj) (by positivity))

lemma Run.nonneg (w : Run D u s M S T) (hi : i ∈ T) (hj : i ∉ S) : 0 ≤ s i := by
  induction w with
  | nil => exact (hj hi).elim
  | @cons S T j t _ ih =>
    by_cases e : i = j
    · rw [e, t.scored]; exact D.score_nn _ _ _
    · exact ih hi (by simp [e,hj])
lemma Step.payment (t : Step D u s M S i) :
    s i ^ 2 - 2*u i^2 ≤
      (∑ a ∈ D.levels, 2*D.value a (insert i S) u/(1+(a:ℝ))^3) -
      ∑ a ∈ D.levels, 2*D.value a S u/(1+(a:ℝ))^3 := by
  rw [← sum_sub_distrib]
  obtain ⟨a,ha,sa⟩ := D.realizes S u i
  refine le_trans ?_ (single_le_sum ?_ ha)
  · rw [t.scored, sa, div_pow, sq_abs, ← sub_div, ← mul_sub]
    have hp : 0 < 1 + (a:ℝ) := by positivity
    have hl := t.increment a
    have hg : 1 ≤ (1+(a:ℝ))^2 := one_le_pow₀ (by simp)
    have hv : (D.fit a S u i)^2 - 2 * u i ^ 2 * (1+(a:ℝ))^2 ≤
        2 * (u i - D.fit a S u i)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (u i)),
        sq_nonneg (2*u i-D.fit a S u i)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hv hp.le,hl]
  · intro b _
    rw [← sub_div, ← mul_sub, ← drop _ _ (subset_insert i S)]
    exact div_nonneg (mul_nonneg (by norm_num) (D.cost_nn _ _)) (by positivity)

lemma size_le (lo : D.Q u ≤ D.K) : size u ≤ D.K/D.δ :=
  (le_div_iff₀ D.pos).mpr (by rw [mul_comm]; exact (D.bot u).trans lo)

lemma Run.scores (w : Run D u s M ∅ univ) (lo : D.Q u ≤ D.K) :
    D.δ * size s ≤ 6 * D.K := by
  have mass := (D.bot u).trans lo
  have ht := w.total (fun i => s i ^ 2 - 2*u i^2)
      (fun S => ∑ a ∈ D.levels, 2*D.value a S u/(1+(a:ℝ))^3) fun _ _ t => t.payment
  simp only [value, D.finish, D.start, D.zero, mul_zero, zero_div, sum_const_zero, sub_zero,
    sum_sub_distrib, ← mul_sum] at ht
  have h : D.δ * (size s - 2*size u) ≤ 2 * D.K * 2 := by
    refine (mul_le_mul_of_nonneg_left ht D.pos.le).trans ?_
    have kp := D.kp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inverse_sq_sum (⌈2*D.C*D.K⌉₊+1)) (by positivity : 0 ≤ 2*D.K))
    unfold levels
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have ha : 0 ≤ (a:ℝ) := by positivity
    have e : D.δ * D.Q u ≤ D.K :=
      (mul_le_of_le_one_left (D.nn _) D.small).trans lo
    rw [show (a:ℝ)+1=1+a by ring]
    unfold cost
    field_simp
    nlinarith only [e, mul_le_mul_of_nonneg_left mass ha]
  linarith only [h,mass]

end Model
end VT73.Eight.Pattern

end
end

section

/-! # Energy of blocks between mistakes -/
noncomputable section
open Finset Real
open scoped Classical
namespace VT73.Eight.Pattern.Model

variable {I : Type} [Fintype I]
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

lemma sum_part (u : I → ℝ) (S : Finset I) : size (part u S) = ∑ i ∈ S, (u i)^2 := by
  simp [size,part,ite_pow]

lemma size_diff (u : I → ℝ) (sub : S ⊆ T) :
    size (part u (T \ S)) = size (part u T) - size (part u S) := by
  simp only [sum_part]
  exact eq_sub_of_add_eq (sum_sdiff sub)

lemma Run.seek (w : Run D u s M S T) {B : Finset I} (ne : B.Nonempty) (sub : B ⊆ T \ S) :
    ∃ U j, Run D u s M S U ∧ j ∈ B ∧ Step D u s M U j ∧
      Run D u s M (insert j U) T ∧ Disjoint B U := by
  induction w with
  | nil =>
    obtain ⟨j,hj⟩ := ne
    simpa using sub hj
  | @cons S T i t w ih =>
    by_cases hi : i ∈ B
    · exact ⟨S,i,.nil _,hi,t,w,disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2⟩
    have h : B ⊆ T \ insert i S := by
      intro j hj
      obtain ⟨ht,hs⟩ := mem_sdiff.mp (sub hj)
      exact mem_sdiff.mpr ⟨ht,by simp [hs, show j ≠ i from fun e => hi (e ▸ hj)]⟩
    obtain ⟨U,j,before,hj,step,after,dis⟩ := ih h
    exact ⟨U,j,.cons t before,hj,step,after,dis⟩

lemma partition_step {r : ℕ} {q : ℝ} (st : S ⊆ U) (ut : U ⊆ T)
    (h : live u (U \ S)) (parts : Pieces D u (T \ U) r q) :
    Pieces D u (T \ S) (r+1) (D.Q (part u (U \ S)) + q) := by
  have dis : Disjoint (U \ S) (T \ U) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 (mem_sdiff.mp h).1
  have eq : U \ S ∪ T \ U = T \ S := by
    ext i
    simp only [mem_union,mem_sdiff]
    by_cases hi : i ∈ U
    · simp [hi,ut hi]
    · simp [hi,show i ∉ S from fun e => hi (st e)]
  simpa only [eq, Nat.zero_add] using Pieces.join dis (.one h) parts

lemma compare_piece (D : Model I) (a : ℝ) (c : 0 ≤ a) (w d : I → ℝ) :
    a*D.Q w ≤ (a+D.C)*(D.Q d + a*size (w-d)) := by
  have h := D.nn (D.C • d + (-a) • (w-d))
  rw [line_formula, D.Q.map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    show d + (w - d) = w by rw [add_comm, sub_add_cancel]] at h
  apply le_of_mul_le_mul_left _ D.cp
  have hc := D.cp
  nlinarith only [h, mul_le_mul_of_nonneg_left (D.top (w-d))
    (show 0 ≤ a*(a+D.C) by positivity)]

def account (D : Model I) (u : I → ℝ) (a : ℕ) (p : ℝ) (S : Finset I) :=
  (a+D.C) * (D.value a S u + (2*a*(1+a)*p-a)*size (part u S))
def bounded (D : Model I) (u : I → ℝ) (a : ℕ) (p : ℝ) (S : Finset I) :=
  ∀ i ∉ S, |D.fit a S u i| ≤ (1+(a:ℝ))*p

lemma piece_sq (tri : ∀ i, ternary (u i)) {a : ℕ} {p : ℝ} (cap : D.bounded u a p S)
    (T : Finset I) :
    size (part u (T \ S) - (D.fit a T u - D.fit a S u)) ≤
      size (D.fit a T u - D.fit a S u) + (2*(1+(a:ℝ))*p-1)*size (part u (T \ S)) := by
  unfold size
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ T \ S
  · obtain ⟨ht,hs⟩ := mem_sdiff.mp h
    simp only [part, h, ite_true, Pi.sub_apply, D.fixed a T u i ht]
    obtain ⟨lo,hi⟩ := abs_le.mp (cap i hs)
    rcases tri i with e | e | e <;> rw [e] <;> nlinarith only [lo,hi]
  · simp [part,h]
    exact le_of_eq (by ring)

lemma piece_bound (tri : ∀ i, ternary (u i)) {a : ℕ} {p : ℝ} (cap : D.bounded u a p S)
    (sub : S ⊆ T) :
    (a:ℝ)*D.Q (part u (T \ S)) ≤ D.account u a p T - D.account u a p S := by
  let d := D.fit a T u - D.fit a S u
  have cp := D.cp
  refine (D.compare_piece a (by positivity) _ d).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (piece_sq tri cap T) (Nat.cast_nonneg a)) _) (by positivity)).trans ?_
  have h : D.Q d + a * size d = D.value a T u - D.value a S u := D.drop a sub u
  unfold account
  rw [size_diff u sub]
  change ((a:ℝ) + D.C) * (D.Q d + a * (size d + _)) ≤ _
  rw [mul_add (a:ℝ) (size d), ← add_assoc, h]
  exact le_of_eq (by ring)
lemma group_path {S : Finset I} {i : I} (tri : ∀ i, ternary (u i)) {a : ℕ} {p : ℝ}
    (ha : a ∈ D.levels) (small : p < 1/2)
    (step : Step D u s M S i) (tail : Run D u s M (insert i S) T)
    (nz : u i ≠ 0) (cap : D.bounded u a p S)
    (B : Finset I) (sub : B ⊆ T \ insert i S) (mist : B ⊆ M) (low : ∀ j ∈ B, s j ≤ p) :
    ∃ q, Pieces D u (T \ S) B.card q ∧
      (a:ℝ)*q ≤ D.account u a p T - D.account u a p S := by
  have liveU : ∀ U, insert i S ⊆ U → live u (U \ S) :=
    fun _ h => ⟨i,mem_sdiff.mpr ⟨h (mem_insert_self _ _),step.fresh⟩,nz⟩
  rcases B.eq_empty_or_nonempty with rfl | ne
  · exact ⟨_,.one (liveU _ tail.sub),piece_bound tri cap ((subset_insert _ _).trans tail.sub)⟩
  obtain ⟨U,j,before,hj,next,after,dis⟩ := tail.seek ne sub
  have sub' : B.erase j ⊆ T \ insert j U := by
    intro k hk
    obtain ⟨ne',hb⟩ := mem_erase.mp hk
    have hu := disjoint_left.mp dis hb
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (sub hb)).1, by simp [ne',hu]⟩
  have cap' : D.bounded u a p U :=
    fun k hk => (next.bounds a ha k hk).trans
      (mul_le_mul_of_nonneg_left (low j hj) (by positivity))
  obtain ⟨q,parts,le⟩ := group_path tri ha small next after
    (next.close (mist hj) ((low _ hj).trans_lt small)) cap' (B.erase j) sub'
    ((erase_subset _ _).trans mist) (fun k hk => low k (mem_of_mem_erase hk))
  have su := (subset_insert i S).trans before.sub
  have ut := (subset_insert j U).trans after.sub
  have parts' := partition_step su ut (liveU U before.sub) parts
  rw [card_erase_add_one hj] at parts'
  refine ⟨_,parts',?_⟩
  rw [mul_add]
  linarith only [le, piece_bound tri cap su]
termination_by B.card
decreasing_by exact card_erase_lt_of_mem hj

lemma Run.pieces (w : Run D u s M ∅ univ) (tri : ∀ i, ternary (u i))
    (root : u D.root ≠ 0) {a : ℕ} {p : ℝ} (ha : a ∈ D.levels)
    (pn : 0 ≤ p) (small : p < 1/2) {B : Finset I} (mist : B ⊆ M) (low : ∀ j ∈ B, s j ≤ p) :
    ∃ q, Pieces D u univ B.card q ∧
      (a:ℝ)*q ≤ (a+D.C)*(D.Q u + 2*a*(1+a)*p*size u) := by
  have ne : (∅ : Finset I) ≠ univ := fun h => notMem_empty D.root (h.symm ▸ mem_univ _)
  have first : D.ask ∅ u = D.root := by simp [ask,pick]
  obtain ⟨t,tail⟩ := w.front ne
  rw [first] at t tail
  have sub : B ⊆ univ \ insert D.root ∅ := by
    intro j hj
    have nj : j ≠ D.root := by
      intro e
      exact (t.error.mp (mist (e ▸ hj))).1 rfl
    simp [nj]
  have cap : D.bounded u a p ∅ := by
    intro j _
    rw [D.start, Pi.zero_apply, abs_zero]
    positivity
  obtain ⟨q,parts,le⟩ := group_path tri ha small t tail root cap B sub mist low
  refine ⟨q,by simpa using parts,?_⟩
  have z : size (part u ∅) = 0 := by simp [sum_part]
  simp only [account, value, part_all, D.start, D.finish, D.zero, z, mul_zero, add_zero, sub_zero] at le
  refine le.trans (le_of_eq ?_)
  unfold cost
  ring
end VT73.Eight.Pattern.Model
end


/-! # The ordered scores of incorrect answers -/
noncomputable section
open Finset Real
open scoped Classical
namespace VT73.Eight.Pattern.Model
variable {I : Type} [Fintype I]
variable (D : Model I)

lemma gamma_pos : 0 < D.γ := by
  unfold γ
  have hp := D.pos
  have hc := D.cp
  positivity

lemma gamma_le : D.γ ≤ 1/256 := by
  have hc := D.cp
  unfold γ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [D.small, one_le_pow₀ D.big (n := 2)]

lemma scale_choice {r : ℕ} (pos : 0 < r) (le : (r:ℝ) ≤ 2*D.K) :
    ∃ a ∈ D.levels, D.C ≤ (a:ℝ) ∧ 2*D.C*D.K ≤ (a:ℝ)*r ∧
        (a:ℝ)*r ≤ 4*D.C*D.K := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast pos
  have ro : 1 ≤ (r:ℝ) := by exact_mod_cast pos
  have cp := D.cp
  have kp := D.kp
  let x := 2*D.C*D.K
  have xp : 0 ≤ x := by unfold x; positivity
  have low : x ≤ (⌈x/r⌉₊:ℝ) * r := (div_le_iff₀ rp).mp (Nat.le_ceil (x/r))
  have le' : D.C * r ≤ x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left le cp.le]
  refine ⟨⌈x/r⌉₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono
    (div_le_self xp ro))), le_of_mul_le_mul_right (le'.trans low) rp, low, ?_⟩
  have up := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg xp rp.le)) rp
  rw [add_mul, div_mul_cancel₀ _ rp.ne', one_mul] at up
  have rx : (r:ℝ) ≤ x := (le_mul_of_one_le_left rp.le D.big).trans le'
  change (⌈x/r⌉₊:ℝ)*r ≤ _
  unfold x at *
  linarith only [up,rx]

/-- Multiplying through by δ before using the mass bound avoids any
assumption on the sign of the mass in this numerical implication. -/
lemma cubic {r a p q cost mass : ℝ}
    (rp : 0 < r) (ca : D.C ≤ a) (low : 2*D.C*D.K ≤ a*r) (up : a*r ≤ 4*D.C*D.K)
    (pn : 0 ≤ p) (le : cost ≤ D.K) (sz : D.δ * mass ≤ D.K)
    (hard : r ≤ q-cost)
    (budget : a*q ≤ (a+D.C)*(cost+2*a*(1+a)*p*mass)) :
    D.γ * (r/D.K)^3 ≤ p := by
  have cp := D.cp
  have kp := D.kp
  have dp := D.pos
  have ap := cp.trans_le ca
  have left : a*r ≤ 2 * ((a+D.C)*2*a*(1+a)*p)*mass := by
    linarith only [budget,low,mul_le_mul_of_nonneg_left hard ap.le,
      mul_le_mul_of_nonneg_left le cp.le]
  have bound : D.δ * (a*r) ≤ 16 * a^3 * p * D.K := by
    have coef : (a+D.C)*(1+a) ≤ (2*a)*(2*a) :=
      mul_le_mul (by linarith only [ca]) (by linarith only [ca,D.big]) (by positivity) (by positivity)
    calc
      _ ≤ D.δ * (2 * ((a+D.C)*2*a*(1+a)*p)*mass) :=
        mul_le_mul_of_nonneg_left left dp.le
      _ = 4*a*p * ((a+D.C)*(1+a)) * (D.δ * mass) := by ring
      _ ≤ 4*a*p * ((a+D.C)*(1+a)) * D.K := mul_le_mul_of_nonneg_left sz (by positivity)
      _ ≤ 4*a*p * ((2*a)*(2*a)) * D.K := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left coef (by positivity)) kp.le
      _ = 16 * a^3 * p * D.K := by ring
  have key : D.δ * r ≤ 16 * a^2 * p * D.K := by
    apply le_of_mul_le_mul_left _ ap
    linarith only [bound]
  have sq : (a*r)^2 ≤ (4*D.C*D.K)^2 := pow_le_pow_left₀ (by positivity) up _
  unfold γ
  field_simp
  linarith only [mul_le_mul_of_nonneg_right key (sq_nonneg r),
    mul_le_mul_of_nonneg_right sq (show 0 ≤ 16*p*D.K by positivity)]
variable {D : Model I} {u s : I → ℝ} {M : Finset I}

theorem Run.cubic (w : Run D u s M ∅ univ) (good : D.Accepted u)
    {B : Finset I} (mist : B ⊆ M) (ne : B.Nonempty) {p : ℝ} (le : ∀ i ∈ B, s i ≤ p) :
    D.γ * ((B.card:ℝ)/D.K)^3 ≤ p := by
  have kp := D.kp
  have count : (B.card:ℝ) ≤ 2*D.K :=
    (Nat.cast_le.mpr (card_le_card mist)).trans (w.mistakes good.tri good.energy)
  obtain ⟨j,hj⟩ := ne
  have pn := (w.nonneg (mem_univ j) (notMem_empty _)).trans (le j hj)
  by_cases small : p < 1/2
  · obtain ⟨a,ha,ca,low,up⟩ := D.scale_choice (card_pos.mpr ⟨j,hj⟩) count
    obtain ⟨q,parts,limit⟩ := w.pieces good.tri good.root ha pn small mist le
    exact D.cubic (Nat.cast_pos.mpr (card_pos.mpr ⟨j,hj⟩)) ca low up pn good.energy
      ((D.bot u).trans good.energy) (good.hard _ _ parts) limit
  · have frac : (B.card:ℝ)/D.K ≤ 2 := (div_le_iff₀ kp).mpr count
    exact (mul_le_mul D.gamma_le (pow_le_pow_left₀ (by positivity) frac 3)
      (by positivity) (by norm_num)).trans (by linarith)

theorem Run.product (w : Run D u s M ∅ univ) (good : D.Accepted u)
    (B : Finset I) (mist : B ⊆ M) :
    D.γ ^ B.card * ((B.card.factorial:ℝ)/D.K^B.card)^3 ≤ ∏ i ∈ B, s i := by
  rcases B.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨j,hj,greatest⟩ := B.exists_max_image s ne
  have bound := w.cubic good mist ne greatest
  have ih := Run.product w good (B.erase j) ((erase_subset _ _).trans mist)
  have hp := D.gamma_pos
  have kp := D.kp
  rw [← prod_erase_mul _ _ hj, ← card_erase_add_one hj]
  refine le_trans (le_of_eq ?_) (mul_le_mul ih bound (by positivity : 0 ≤ D.γ *
      ((B.card:ℝ)/D.K)^3) (prod_nonneg fun i _ => w.nonneg (mem_univ _) (notMem_empty _)))
  rw [← card_erase_add_one hj, Nat.factorial_succ, Nat.cast_mul, pow_succ D.γ, pow_succ D.K, mul_comm (D.K ^ _), mul_div_mul_comm]
  ring
termination_by B.card
decreasing_by exact card_erase_lt_of_mem hj

end VT73.Eight.Pattern.Model

end
end

section

/-! # Distribution on paths of the adaptive decision tree -/
noncomputable section
open Finset Real
open scoped Classical
namespace VT73.Eight.Pattern.Model
variable {I : Type} [Fintype I]
variable {D : Model I} {u s : I → ℝ} {M S : Finset I} {i : I}

lemma guess_in (v : ℝ) : guess v ∈ alphabet := by
  unfold guess
  split_ifs <;> simp [alphabet]

omit [Fintype I] in
lemma answers (h : ternary (u i)) : u i ∈ alphabet := by
  simpa [alphabet, ternary] using h

def fee (D : Model I) (s : I → ℝ) (M : Finset I) (i : I) : ℝ :=
  (if i = D.root then 1/2 else 1) *
  (if i ∈ M then D.δ * s i ^ 2 else 1) / (1+2*D.δ*s i^2)
def share (D : Model I) (i : I) (b g v : ℝ) : ℝ :=
  if i = D.root then (if v = 0 then 0 else 1/2)
  else (if v = guess g then 1 else D.δ*b^2)/(1+2*D.δ*b^2)

lemma fee_nn (D : Model I) (s : I → ℝ) (M : Finset I) (i : I) : 0 ≤ D.fee s M i := by
  have hp := D.pos
  unfold fee
  split_ifs <;> positivity

lemma share_nn (D : Model I) (i : I) (b g v : ℝ) : 0 ≤ D.share i b g v := by
  have hp := D.pos
  unfold share
  split_ifs <;> positivity

lemma share_sum (D : Model I) (i : I) (b g : ℝ) :
    ∑ v ∈ alphabet, D.share i b g v = 1 := by
  by_cases e : i = D.root
  · norm_num [share,e,alphabet]
  have hp := D.pos
  have card : alphabet.card = 3 := by norm_num [alphabet]
  have er : (alphabet.erase (guess g)).card = 2 := by
    rw [card_erase_of_mem (guess_in g), card]
  rw [← sum_erase_add _ _ (guess_in g)]
  have eq : ∀ v ∈ alphabet.erase (guess g), D.share i b g v =
      D.δ*b^2/(1+2*D.δ*b^2) := by
    intro v hv
    rw [share, ite_eq_right e, ite_eq_right (mem_erase.mp hv).1]
  rw [sum_congr rfl eq, sum_const, er, share, ite_eq_right e, ite_eq_left rfl]
  rw [two_smul]
  field_simp
  ring

lemma Step.fee_le (t : Step D u s M S i) (root : u D.root ≠ 0) :
    D.fee s M i ≤ D.share i (D.score S u i) (D.fit 0 S u i) (u i) := by
  unfold fee share
  rw [← t.scored]
  by_cases e : i = D.root
  · have nm : i ∉ M := fun m => (t.error.mp m).1 e
    rw [ite_eq_left e, ite_eq_right nm, ite_eq_left e, ite_eq_right (by rw [e]; exact root), mul_one]
    have hp := D.pos
    exact div_le_self (by positivity) (by exact le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right e, ite_eq_right e, one_mul]
  by_cases h : u i = guess (D.fit 0 S u i)
  · rw [ite_eq_right (fun m => (t.error.mp m).2 h), ite_eq_left h]
  · rw [ite_eq_left (t.error.mpr ⟨e,h⟩), ite_eq_right h]
theorem tree_sum (D : Model I) (scores : (I → ℝ) → I → ℝ)
    (miss : (I → ℝ) → Finset I) (S : Finset I) (F : Finset (I → ℝ))
    (good : ∀ u ∈ F, D.Accepted u) (paths : ∀ u ∈ F, D.Run u (scores u) (miss u) S univ)
    (agree : ∀ u ∈ F, ∀ v ∈ F, fits S u v) :
    (∑ u ∈ F, ∏ j ∈ Sᶜ, D.fee (scores u) (miss u) j) ≤ 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · simp
  by_cases done : S = univ
  · subst S
    have h : F = {u} := by
      ext v
      rw [mem_singleton]
      exact ⟨fun hv => funext fun i => agree u hu v hv i (mem_univ _), fun e => e.symm ▸ hu⟩
    simp [h]
  let i := D.ask S u
  let b := D.score S u i
  let g := D.fit 0 S u i
  have hi : i ∉ S := D.fresh done u
  have at_i (v) (hv : v ∈ F) : Step D v (scores v) (miss v) S i ∧
      Run D v (scores v) (miss v) (insert i S) univ := by
    unfold i
    rw [(D.agree (agree u hu v hv)).2]
    exact (paths v hv).front done
  have letters : ∀ v ∈ F, v i ∈ alphabet := fun v hv => answers ((good v hv).tri i)
  rw [← sum_fiberwise_of_maps_to (g := fun v => v i) letters,
    ← D.share_sum i b g]
  refine sum_le_sum fun x _ => ?_
  let G := F.filter fun v => v i = x
  have sub : G ⊆ F := filter_subset _ _
  have branches : ∀ v ∈ G, ∀ w ∈ G, fits (insert i S) v w := by
    intro v hv w hw j hj
    rcases mem_insert.mp hj with rfl | hj'
    · exact (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
    exact agree v (sub hv) w (sub hw) j hj'
  have ih := tree_sum D scores miss (insert i S) G
    (fun v hv => good v (sub hv)) (fun v hv => (at_i v (sub hv)).2) branches
  refine le_trans ?_ (mul_le_of_le_one_right (D.share_nn i b g x) ih)
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hv' := sub hv
  rw [← mul_prod_erase _ _ (mem_compl.mpr hi), compl_insert]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => D.fee_nn _ _ _)
  have e := agree u hu v hv'
  unfold b g
  rw [(D.agree e).1, D.same 0 e, ← (mem_filter.mp hv).2]
  exact (at_i v hv').1.fee_le (good v hv').root
termination_by Sᶜ.card
decreasing_by
  rw [compl_insert]
  exact card_erase_lt_of_mem (mem_compl.mpr hi)

lemma base_pos (D : Model I) : 0 < D.base := mul_pos D.pos (sq_pos_of_pos D.gamma_pos)

lemma base_le (D : Model I) : D.base ≤ 1 := by
  have h : D.γ ≤ 1 := D.gamma_le.trans (by norm_num)
  exact (mul_le_of_le_one_left (sq_nonneg _) D.small).trans (pow_le_one₀ D.gamma_pos.le h)

lemma branch_mass (D : Model I) (s : I → ℝ) (M : Finset I) :
    (∏ i, D.fee s M i) = (1/2 * (D.δ ^ M.card * (∏ i ∈ M, s i)^2)) /
      ∏ i, (1+2*D.δ*s i^2) := by
  unfold fee
  rw [prod_div_distrib, prod_mul_distrib, Fintype.prod_ite_eq' D.root (fun _ => (1:ℝ)/2),
    Fintype.prod_ite_mem M (fun i => D.δ * s i ^ 2), prod_mul_distrib, prod_const,
    prod_pow]

lemma Run.denominator (w : D.Run u s M ∅ univ) (lo : D.Q u ≤ D.K) :
    (∏ i, (1+2*D.δ*s i^2)) ≤ exp (12*D.K) := by
  have hp := D.pos
  calc
    _ ≤ ∏ i, exp (2*D.δ*s i^2) := prod_le_prod₀ (fun _ _ => by positivity)
      fun i _ => by rw [add_comm]; exact add_one_le_exp _
    _ = exp (2*D.δ*size s) := by rw [← exp_sum, ← mul_sum]; rfl
    _ ≤ exp (12*D.K) := exp_le_exp.mpr (by linarith only [w.scores lo])

lemma factorial_bound {K : ℝ} (kp : 0 < K) (n : ℕ) :
    exp (-K) ≤ (n.factorial:ℝ)/K^n := by
  have h := pow_div_factorial_le_exp K kp.le n
  rw [div_le_iff₀ (by positivity)] at h
  rw [exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (exp _)]
  exact h

lemma Run.numerator (w : D.Run u s M ∅ univ) (good : D.Accepted u) :
    exp ((2*D.K)*log D.base) * exp (-6*D.K) ≤ D.δ ^ M.card * (∏ i ∈ M, s i)^2 := by
  have hp := D.pos
  have gp := D.gamma_pos
  have kp := D.kp
  have bound : exp ((2*D.K)*log D.base) ≤ D.base ^ M.card := by
    rw [← exp_log (pow_pos D.base_pos M.card), log_pow, exp_le_exp]
    exact mul_le_mul_of_nonpos_right (w.mistakes good.tri good.energy)
      (log_nonpos D.base_pos.le D.base_le)
  have bound' : exp (-6*D.K) ≤ ((M.card.factorial:ℝ)/D.K^M.card)^6 := by
    rw [show (-6:ℝ)*D.K = (↑(6:ℕ):ℝ)*(-D.K) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (factorial_bound kp _) _
  refine (mul_le_mul bound bound' (exp_pos _).le (pow_nonneg D.base_pos.le _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (w.product good M (Subset.refl _)) 2) (by positivity))
  unfold base
  simp only [mul_pow]
  ring

end VT73.Eight.Pattern.Model

end
end

section

/-! # Counting irreducible words -/
noncomputable section
open Finset Real
open scoped Classical

namespace VT73.Eight.Pattern.Model
variable {I : Type} [Fintype I]
variable {D : Model I} {u s : I → ℝ} {M : Finset I}

theorem Run.leaf (w : D.Run u s M ∅ univ) (good : D.Accepted u) :
    1 / (2*exp (D.rate*D.K)) ≤ ∏ i, D.fee s M i := by
  have dp := D.pos
  have pos : 0 < ∏ i, (1+2*D.δ*s i^2) := prod_pos fun _ _ => by positivity
  rw [branch_mass]
  refine le_trans (le_of_eq ?_) (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (w.numerator good) (by norm_num : 0 ≤ (1:ℝ)/2))
    pos (w.denominator good.energy))
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← exp_add]
  have e : exp ((2*D.K)*log D.base + -6*D.K) * exp (D.rate*D.K) = exp (12*D.K) := by
    rw [← exp_add, rate]
    congr 1
    ring
  rw [← e]
  ring

theorem count (D : Model I) (F : Finset (I → ℝ)) (good : ∀ u ∈ F, D.Accepted u) :
    (F.card:ℝ) ≤ 2*exp (D.rate*D.K) := by
  choose scores miss paths using fun u => D.recorded u ∅
  have h := D.tree_sum scores miss ∅ F good (fun u _ => paths u)
    (by intro u _ v _ i hi; simp at hi)
  rw [compl_empty] at h
  have le := (sum_le_sum fun u hu => (paths u).leaf (good u hu)).trans h
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),one_mul] at le
  exact le

variable (D : Model I)
lemma rate_formula : D.rate = 18+4*log 256+8*log D.C-6*log D.δ := by
  have dp := D.pos
  have cp := D.cp
  unfold rate base γ
  rw [log_mul (by positivity) (by positivity), log_pow,
      log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  push_cast
  ring

theorem polynomial (F : Finset (I → ℝ)) (good : ∀ u ∈ F, D.Accepted u)
    {Λ A : ℝ} (pos : 0 < Λ) (large : 1 ≤ log Λ) (floor : Λ^(-A) ≤ D.δ) :
    (F.card:ℝ) ≤ Λ^(exponent D.C A * D.K) := by
  have low := log_le_log (rpow_pos_of_pos pos _) floor
  rw [log_rpow pos] at low
  have kp := D.kp
  have p256 := log_nonneg (by norm_num : (1:ℝ) ≤ 256)
  have pc := log_nonneg D.big
  have rate : 1 + D.rate ≤ log Λ * exponent D.C A := by
    rw [rate_formula, exponent]
    linarith only [low,mul_le_mul_of_nonneg_right large
      (show 0 ≤ 19+4*log 256+8*log D.C by positivity)]
  refine (D.count F good).trans ?_
  rw [rpow_def_of_pos pos, ← exp_log (by norm_num : (0:ℝ)<2), ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right rate kp.le,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), D.two]

end VT73.Eight.Pattern.Model

namespace VTHam.Layers
open VT73.Eight.Pattern VT73.Eight.Pattern.Model
variable {I : Type} [Fintype I]

def irreducibleWords (D : Model I) : Finset (I → ℝ) :=
  D.patterns.filter (fun u => u D.root ≠ 0 ∧ D.Q u ≤ D.K)

theorem mem_irreducibleWords (D : Model I) (u : I → ℝ) :
    u ∈ irreducibleWords D ↔ D.Accepted u := by
  rw [irreducibleWords,mem_filter,member]
  exact ⟨fun ⟨⟨tri,_,hard⟩,root,energy⟩ => ⟨tri,root,energy,hard⟩,
    fun h => ⟨⟨h.tri,fun e => h.root (congrFun e _),h.hard⟩,h.root,h.energy⟩⟩

theorem irreducible_count (D : Model I) :
    ((irreducibleWords D).card : ℝ) ≤
      2 * exp ((18 + 4 * log 256 + 8 * log D.C - 6 * log D.δ) * D.K) := by
  rw [← D.rate_formula]
  exact D.count _ fun u h => (mem_irreducibleWords D u).mp h

def countCoefficient (C : ℝ) : ℝ :=
  7 + (18 + 4 * log 256 + 8 * log C) / log 2

theorem irreducible_count_log (D : Model I) :
    ((irreducibleWords D).card : ℝ) ≤
      exp (countCoefficient D.C * D.K * log (2 / D.δ)) := by
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have l256 := log_nonneg (by norm_num : (1:ℝ)≤256)
  have lc := log_nonneg D.big
  have ld := log_nonpos D.pos.le D.small
  have h : 18 + 4 * log 256 + 8 * log D.C - 6 * log D.δ + log 2 ≤
      countCoefficient D.C * log (2/D.δ) := by
    rw [countCoefficient, log_div (by norm_num) D.pos.ne', add_mul,
      mul_sub (_ / _), div_mul_cancel₀ _ l2.ne']
    linarith only [ld,l2,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (18 + 4 * log 256 + 8 * log D.C) / log 2 by positivity) ld]
  refine (irreducible_count D).trans ?_
  conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h D.kp.le,
    le_mul_of_one_le_left l2.le (show 1 ≤ D.K by linarith [D.two])]

theorem test_of_irreducible (D : Model I) (f : I → ℝ → ℝ)
    (zero : ∀ i, f i 0 = 0) {α : ℝ} (pos : 0 ≤ α)
    (bound : ∀ u ∈ D.patterns, tested f u ≤ α * (D.Q u - 1))
    (u : I → ℝ) (tri : ∀ i, ternary (u i)) :
    tested f u ≤ α * D.Q u := by
  by_cases z : u = 0
  · simp [z,tested,zero]
  have h := D.split_test f zero α pos
    (fun v tr nz hard => bound v ((D.member v).mpr ⟨tr,nz,hard⟩)) u tri z
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) pos)
end VTHam.Layers

end
end

section

/-! # Weighted counts on energy levels -/
noncomputable section
open Finset Real
open scoped Classical
namespace VT73.Eight.Pattern.Model
variable {I : Type} [Fintype I]
variable {D : Model I} {u : I → ℝ} {S : Finset I}

lemma Pieces.transfer {E : Model I} (same : E.Q = D.Q) {n : ℕ} {q : ℝ}
    (p : Pieces D u S n q) : Pieces E u S n q := by
  induction p with
  | one nz => rw [← same]; exact .one nz
  | join dis _ _ l r => exact .join dis l r

structure Rooted (D : Model I) (u : I → ℝ) : Prop where
  tri : ∀ i, ternary (u i)
  root : u D.root ≠ 0
  hard : D.Hard u

lemma Rooted.two (g : D.Rooted u) : 2 ≤ D.Q u := by
  have h := D.low u D.root
  rcases g.tri D.root with e|e|e
  · norm_num [e] at h; exact h
  · exact (g.root e).elim
  · norm_num [e] at h; exact h

lemma Rooted.accept {K : ℝ} (g : D.Rooted u) (k : 2 ≤ K) (le : D.Q u ≤ K) :
    Accepted {D with K := K, two := k} u :=
  ⟨g.tri,g.root,le,fun _ _ p => g.hard _ _ (Pieces.transfer (D := {D with K := K, two := k}) (E := D) rfl p)⟩

variable {L A B c K x : ℝ}

lemma one_weight (lp : 0 < L) (large : 1 ≤ log L) (cp : 0 ≤ c) (k : 2 ≤ K)
    (half : K ≤ 2*x) (up : x ≤ K) :
    2 * L^(-(c*x/16)) * exp x ≤ L^((2-c/32)*K) := by
  have lg : 0 ≤ log L := le_trans zero_le_one large
  have kp : 0 ≤ K := by linarith
  rw [rpow_def_of_pos lp,rpow_def_of_pos lp]
  conv_lhs => lhs; lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left half (mul_nonneg cp lg),
    mul_le_mul_of_nonneg_right large kp,up,k,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem level_sum (D : Model I) (F : Finset (I → ℝ)) (w : (I → ℝ) → ℝ)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c) (k : 2 ≤ K)
    (good : ∀ u ∈ F, D.Rooted u)
    (level : ∀ u ∈ F, K ≤ 2 * D.Q u ∧ D.Q u ≤ K)
    (tail : ∀ u ∈ F, w u ≤ 2 * L^(-(c*D.Q u/16)) * exp (D.Q u)) :
    ∑ u ∈ F, w u ≤ L^(-B*K) := by
  let E := {D with K := K, two := k}
  have cnt : (F.card:ℝ) ≤ L^(exponent D.C A * K) :=
    E.polynomial F (fun u hu => (good u hu).accept k (level u hu).2) lp large floor
  have h := sum_le_sum fun u hu => (tail u hu).trans
    (one_weight lp large cp k (level u hu).1 (level u hu).2)
  rw [sum_const,nsmul_eq_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right cnt (by positivity)).trans ?_)
  rw [← rpow_add lp, rpow_def_of_pos lp, rpow_def_of_pos lp, exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [large])
  linarith only [mul_le_mul_of_nonneg_right budget (by linarith : 0 ≤ K)]

private lemma shrink (lp : 0 < L) (large : 1 ≤ log L) (b : 1 ≤ B) (j : ℕ) :
    2 * L^(-B*((j:ℝ)+2)) ≤ L^(-B*((j:ℝ)+1)) := by
  have two : 2 ≤ L := by linarith only [large,log_le_sub_one_of_pos lp]
  have h : 2 * L^(-B) ≤ 1 := by
    rw [Real.rpow_neg lp.le,← div_eq_mul_inv, div_le_iff₀ (by positivity),one_mul]
    exact two.trans (Real.self_le_rpow_of_one_le (by linarith only [two]) b)
  rw [show -B*((j:ℝ)+2) = -B + -B*((j:ℝ)+1) by ring, rpow_add lp, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h

def index (D : Model I) (u : I → ℝ) := ⌈D.Q u⌉₊ - 2

lemma Rooted.index_bounds (g : D.Rooted u) :
    (D.index u:ℝ) + 2 ≤ 2 * D.Q u ∧ D.Q u ≤ (D.index u:ℝ) + 2 := by
  have h := Nat.le_ceil (D.Q u)
  have hlo : (2 : ℕ) ≤ ⌈D.Q u⌉₊ := by exact_mod_cast g.two.trans h
  have e : (D.index u:ℝ) + 2 = ⌈D.Q u⌉₊ := by
    unfold index
    exact_mod_cast Nat.sub_add_cancel hlo
  rw [e]
  exact ⟨by linarith only [g.two,Nat.ceil_lt_add_one (by linarith [g.two] : 0 ≤ D.Q u)],h⟩
theorem total (D : Model I) (F : Finset (I → ℝ)) (w : (I → ℝ) → ℝ)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (b : 1 ≤ B) (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c)
    (good : ∀ u ∈ F, D.Rooted u)
    (tail : ∀ u ∈ F, w u ≤ 2 * L^(-(c*D.Q u/16)) * exp (D.Q u)) :
    ∑ u ∈ F, w u ≤ L^(-B) := by
  -- Remove only the lowest occupied level. The remaining tail costs no
  -- more than a second copy of that same level.
  have cut (U : Finset (I → ℝ)) :
      U ⊆ F → ∀ j : ℕ, (∀ u ∈ U, j ≤ D.index u) →
        ∑ u ∈ U, w u ≤ L^(-B*((j:ℝ)+1)) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro sub j low
      rcases eq_empty_or_nonempty U with e|e
      · rw [e,sum_empty]
        positivity
      obtain ⟨v,hv,first⟩ := U.exists_min_image D.index e
      let a := D.index v
      let test (u : I → ℝ) := D.index u = a
      have top : ∑ u ∈ U.filter test, w u ≤ L^(-B*((a:ℝ)+2)) := by
        apply D.level_sum _ w lp large floor cp budget (by simp)
        · exact fun u hu => good u (sub (mem_filter.mp hu).1)
        · intro u hu
          have k := (good u (sub (mem_filter.mp hu).1)).index_bounds
          rwa [show D.index u = a from (mem_filter.mp hu).2] at k
        exact fun u hu => tail u (sub (mem_filter.mp hu).1)
      have strict : U.filter (fun u => ¬ test u) ⊂ U :=
        filter_ssubset.mpr ⟨v,hv,fun h => h rfl⟩
      have rem := ih _ strict (strict.1.trans sub) (a+1) (by
        intro u hu
        obtain ⟨mem,ne⟩ := mem_filter.mp hu
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (first u mem) (Ne.symm ne)))
      rw [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num] at rem
      rw [← sum_filter_add_sum_filter_not U test w]
      refine (add_le_add top rem).trans ?_
      rw [← two_mul]
      refine (shrink lp large b a).trans (Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ L by linarith only [large,log_le_sub_one_of_pos lp]) ?_)
      exact mul_le_mul_of_nonpos_left
        (add_le_add_left (by exact_mod_cast low v hv : (j:ℝ) ≤ a) 1)
        (by linarith only [b])
  simpa using cut F (by rfl) 0 (fun _ _ => Nat.zero_le _)

variable (D : Model I)
lemma change_root (u) (h : u ∈ D.patterns) (i : I) (hi : u i ≠ 0) :
    Rooted {D with root := i} u := by
  obtain ⟨tri,_,hard⟩ := (D.member u).mp h
  exact ⟨tri,hi,fun _ _ p => hard _ _ (Pieces.transfer (D := {D with root := i}) (E := D) rfl p)⟩

theorem incident_total (S : Finset I) (w : (I → ℝ) → ℝ)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (b : 1 ≤ B) (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c)
    (nn : ∀ u ∈ D.patterns, 0 ≤ w u)
    (paid : ∀ u ∈ D.patterns, 0 < w u → ∃ i ∈ S, u i ≠ 0)
    (tail : ∀ u ∈ D.patterns, w u ≤ 2 * L^(-(c*D.Q u/16)) * exp (D.Q u)) :
    ∑ u ∈ D.patterns, w u ≤ S.card * L^(-B) := by
  have h (i : I) : ∑ u ∈ D.patterns with u i ≠ 0, w u ≤ L^(-B) := by
    apply total {D with root := i} _ _ lp large floor b cp budget
    · intro u hu
      obtain ⟨hu,hi⟩ := mem_filter.mp hu
      exact D.change_root u hu i hi
    · exact fun u hu => tail u (mem_filter.mp hu).1
  have sum := sum_le_sum (s := S) fun i _ => h i
  simp only [sum_const,nsmul_eq_mul, sum_filter] at sum
  rw [sum_comm] at sum
  refine le_trans (sum_le_sum ?_) sum
  intro u hu
  have nw := nn u hu
  have nni : ∀ i ∈ S, (0:ℝ) ≤ if u i ≠ 0 then w u else 0 :=
    fun _ _ => by split <;> simp [nw]
  rcases nw.eq_or_lt with z|pos
  · exact z.ge.trans (sum_nonneg nni)
  obtain ⟨i,hi,nz⟩ := paid u hu pos
  simpa only [ite_eq_left nz] using single_le_sum nni hi
end VT73.Eight.Pattern.Model

end
end
