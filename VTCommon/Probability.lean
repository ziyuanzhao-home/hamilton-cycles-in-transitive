/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Basic
import VTCommon.WalkCost

section

/-! Product distributions on independent finite choices. -/

noncomputable section
open Finset
open scoped Classical

namespace VT73.Simplified

def laws (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

variable {I V : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]

def joint (p : (i : I) → Q i → ℝ) (y : (i : I) → Q i) := ∏ i, p i (y i)

lemma joint_total (p : (i : I) → Q i → ℝ) (hp : ∀ i, p i ∈ laws (Q i)) :
    ∑ y, joint p y = 1 := by
  unfold joint
  rw [← Fintype.prod_sum p]
  exact prod_eq_one fun i _ => (hp i).2

lemma hit_nn (s : Set V) (x : V) : 0 ≤ hit s x := by
  unfold hit
  split <;> simp

end VT73.Simplified

open VT73.Simplified

namespace VT73.Selection
variable {I B : Type*} {Q : I → Type*}

def Depends (S : Finset I) (A : (∀ i, Q i) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (A x ↔ A y)

def mix (S : Finset I) (x y : ∀ i, Q i) : ∀ i, Q i :=
  fun i => if i ∈ S then x i else y i

def exchange (S : Finset I) : Equiv.Perm ((∀ i, Q i) × (∀ i, Q i)) :=
  Function.Involutive.toPerm
    (fun z => (mix S z.1 z.2, mix S z.2 z.1))
    (by
      rintro ⟨x,y⟩
      apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mix,h])

variable [Fintype I] [∀ i, Fintype (Q i)] (p : (i : I) → Q i → ℝ)

def prob (A : (∀ i, Q i) → Prop) := ∑ x, if A x then joint p x else 0

lemma joint_pos (hp : ∀ i, p i ∈ laws (Q i)) (x : ∀ i, Q i) : 0 ≤ joint p x := by
  exact prod_nonneg fun i _ => (hp i).1 _

lemma prob_nn (hp : ∀ i, p i ∈ laws (Q i)) (A : (∀ i, Q i) → Prop) : 0 ≤ prob p A := by
  apply sum_nonneg
  intro x _
  exact ite_nonneg (joint_pos p hp x) le_rfl

omit [∀ i, Fintype (Q i)] in
lemma mix_weight (S : Finset I) (x y : ∀ i, Q i) :
    joint p (mix S x y) * joint p (mix S y x) = joint p x * joint p y := by
  unfold joint
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [mix,h,mul_comm]

end VT73.Selection

open VT73.Selection

namespace VT73.Sample
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

def E (p : (i : I) → Q i → ℝ) (f : (∀ i, Q i) → ℝ) := ∑ x, joint p x * f x

variable {f g : (∀ i, Q i) → ℝ}

lemma E_congr (p : (i : I) → Q i → ℝ) (h : ∀ x, f x = g x) : E p f = E p g := by
  rw [funext h]

lemma E_le (hp : ∀ i, p i ∈ laws (Q i)) (h : ∀ x, f x ≤ g x) : E p f ≤ E p g := by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (joint_pos p hp x)

lemma E_nn (hp : ∀ i, p i ∈ laws (Q i)) (h : ∀ x, 0 ≤ f x) : 0 ≤ E p f := by
  exact sum_nonneg fun x _ => mul_nonneg (joint_pos p hp x) (h x)

lemma positive_summand {α : Type*} {s : Finset α} {z : α → ℝ} (h : 0 < ∑ a ∈ s, z a) :
    ∃ a ∈ s, 0 < z a := by
  by_contra! h'
  exact (not_le.mpr h) (sum_nonpos h')

lemma E_positive (hp : ∀ i, p i ∈ laws (Q i)) (h : ∀ x, 0 < f x) : 0 < E p f := by
  obtain ⟨x,hx,px⟩ := positive_summand
    (show 0 < ∑ x, joint p x by rw [joint_total p hp]; exact zero_lt_one)
  exact sum_pos' (fun y _ => mul_nonneg (joint_pos p hp y) (h y).le)
    ⟨x,hx,mul_pos px (h x)⟩

lemma E_const (hp : ∀ i, p i ∈ laws (Q i)) (a : ℝ) : E p (fun _ => a) = a := by
  rw [E, ← sum_mul, joint_total p hp, one_mul]

variable (p) (f g) in
lemma E_add : E p (fun x => f x + g x) = E p f + E p g := by
  simp only [E, mul_add, sum_add_distrib]

variable (p) (f g) in
lemma E_sub : E p (fun x => f x - g x) = E p f - E p g := by
  simp only [E, mul_sub, sum_sub_distrib]

variable (p) in
lemma E_mul (c : ℝ) (f : (∀ i, Q i) → ℝ) : E p (fun x => c*f x) = c*E p f := by
  rw [E, E, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

variable (p) in
lemma E_sum (S : Finset B) (v : (∀ i, Q i) → B → ℝ) :
    E p (fun x => ∑ b ∈ S, v x b) = ∑ b ∈ S, E p (fun x => v x b) := by
  simp only [E, mul_sum]
  exact sum_comm

def Reads (S : Finset I) (f : (∀ i, Q i) → ℝ) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def redraw (p : (i : I) → Q i → ℝ) (S : Finset I) (f : (∀ i, Q i) → ℝ)
    (x : ∀ i, Q i) := E p fun y => f (mix S y x)

/-- Swapping the coordinates outside S preserves the product weight of a pair. -/
theorem redraw_E (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset I) (f : (∀ i, Q i) → ℝ) :
    E p (redraw p S f) = E p f := by
  let F := fun z : (∀ i, Q i) × (∀ i, Q i) => joint p z.1 * joint p z.2 * f z.2
  calc
    _ = ∑ z, F (exchange S z) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      simp only [redraw, E, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      change joint p x * (joint p y * f (mix S y x)) =
        joint p (mix S x y) * joint p (mix S y x) * f (mix S y x)
      rw [mix_weight, mul_assoc]
    _ = ∑ z, F z := Equiv.sum_comp (exchange S) F
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [F, mul_assoc, ← mul_sum, ← sum_mul, joint_total p hp, one_mul]
      rfl

variable (p) in
lemma redraw_reads {S : Finset I} {f : (∀ i, Q i) → ℝ} (h : Reads S f) (k : I) :
    Reads (S.erase k) (redraw p {k} f) := by
  intro x y agree
  apply E_congr
  intro z
  apply h
  intro i hi
  by_cases e : i = k
  · simp [mix,e]
  · simp only [mix, mem_singleton, e, if_false, agree i (mem_erase.mpr ⟨e,hi⟩)]

lemma prob_E (p : (i : I) → Q i → ℝ) (A : (∀ i, Q i) → Prop) :
    prob p A = E p (fun x => if A x then 1 else 0) := by
  simp only [prob, E, mul_ite, mul_one, mul_zero]

variable {A : Type*} [Fintype A]

lemma conditional (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset I) (J : (∀ i, Q i) → A)
    (sel : ∀ x y, (∀ i ∈ S, x i = y i) → J x = J y)
    (bad : A → (∀ i, Q i) → Prop)
    (indep : ∀ a x y, (∀ i, i ∉ S → x i = y i) → (bad a x ↔ bad a y))
    {K : ℝ} (tail : ∀ a, prob p (bad a) ≤ K) :
    prob p (fun x => bad (J x) x) ≤ K := by
  rw [prob_E, ← redraw_E hp Sᶜ]
  refine (E_le (g := fun _ => K) hp ?_).trans_eq (E_const hp K)
  intro x
  refine le_trans ?_ (tail (J x))
  rw [prob_E]
  apply le_of_eq
  apply E_congr
  intro y
  have ej := sel (mix Sᶜ y x) x (fun i hi => by simp [mix,hi])
  have eb := indep (J x) (mix Sᶜ y x) y (fun i hi => by simp [mix,hi])
  simp only [ej,eb]

end VT73.Sample
end

end

section

/-! Weighted local lemma on finite product spaces. -/

noncomputable section
open Finset Real VT73.Sample VT73.Simplified
open scoped Classical

namespace VT73.Selection

variable {B : Type*}

lemma exp_charge {x : ℝ} (xn : 0 ≤ x) (xs : x ≤ 1/2) :
    1 ≤ exp (2*x) * (1-x) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x))
    (show 0 ≤ 1-x by linarith)
  exact le_trans (by nlinarith) h

lemma restore (P : Finset B → ℝ) (q : B → ℝ) (T U : Finset B)
    (sep : Disjoint T U)
    (step : ∀ S : Finset B, S.card < (T ∪ U).card → ∀ b ∉ S,
      P S ≤ exp (2*q b) * P (insert b S)) :
    P T ≤ exp (2 * ∑ b ∈ U, q b) * P (T ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert b U hb ih =>
    rw [union_insert, sum_insert hb, mul_add, exp_add, mul_comm (exp _), mul_assoc]
    have nb : b ∉ T ∪ U := by
      simp only [mem_union, hb, or_false]
      exact fun h => disjoint_left.mp sep h (mem_insert_self ..)
    specialize ih (sep.mono_right (subset_insert _ _)) (fun S hs =>
      step S (lt_trans hs (by rw [union_insert, card_insert_of_notMem nb]; omega)))
    exact ih.trans (mul_le_mul_of_nonneg_left
      (step (T ∪ U) (by rw [union_insert, card_insert_of_notMem nb]; omega) b nb)
      (exp_pos _).le)

/-- Bound the cost of inserting one event by induction on the forbidden set.
Only the events sharing coordinates need to be put back. -/
theorem local_lemma (P : Finset B → ℝ) (p q : B → ℝ) (near : B → B → Prop)
    (P0 : P ∅ = 1) (nn : ∀ S, 0 ≤ P S) (pn : ∀ b, 0 ≤ p b)
    (bound : ∀ b, 0 ≤ q b ∧ q b ≤ 1/2)
    (shadow : ∀ b S, b ∉ S → P S - P (insert b S) ≤
      p b * P (S.filter fun c => ¬ near b c))
    (charge : ∀ b (S : Finset B), b ∉ S →
      p b * exp (2 * ∑ c ∈ S.filter (near b), q c) ≤ q b) :
    ∀ S : Finset B, 0 < P S := by
  have step : ∀ n : ℕ, ∀ S : Finset B, S.card = n → ∀ b ∉ S,
      P S ≤ exp (2*q b) * P (insert b S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hs b hb
      let T := S.filter fun c => ¬ near b c
      let U := S.filter (near b)
      have split : T ∪ U = S := union_comm _ _ |>.trans (filter_union_filter_not_eq _ _)
      have dis : Disjoint T U := by
        exact disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have rest := restore P q T U dis (fun A ha =>
        ih A.card (by rwa [split,hs] at ha) A rfl)
      rw [split] at rest
      have bound' : P S - P (insert b S) ≤ q b * P S :=
        (shadow b S hb).trans <| (mul_le_mul_of_nonneg_left rest (pn b)).trans <| by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (charge b S hb) (nn S)
      calc
        _ = 1 * P S := (one_mul _).symm
        _ ≤ exp (2*q b) * (1-q b) * P S :=
          mul_le_mul_of_nonneg_right (exp_charge (bound b).1 (bound b).2) (nn S)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith only [bound']) (exp_pos _).le
  intro S
  induction S using Finset.induction_on with
  | empty => rw [P0]; exact one_pos
  | @insert b S hb ih =>
    exact pos_of_mul_pos_right (lt_of_lt_of_le ih (step _ S rfl b hb)) (exp_pos _).le

variable {I : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  (p : (i : I) → Q i → ℝ)

lemma factor (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset I)
    (A D : (∀ i, Q i) → Prop) (a : Depends S A)
    (d : ∀ x y, (∀ i, i ∉ S → x i = y i) → (D x ↔ D y)) :
    prob p (fun x => A x ∧ D x) = prob p A * prob p D := by
  rw [prob_E, ← redraw_E hp S, prob_E p D, ← E_mul]
  apply E_congr
  intro x
  unfold redraw
  by_cases hx : D x
  · simp only [hx, ite_true, mul_one]
    rw [prob_E]
    apply E_congr
    intro y
    have ha := a (mix S y x) y (fun i hi => by simp [mix,hi])
    have hd := d (mix S y x) x (fun i hi => by simp [mix,hi])
    simp only [ha, hd, hx, and_true]
  · simp only [hx, ite_false, mul_zero]
    refine Eq.trans ?_ (E_const hp 0)
    apply E_congr
    intro y
    have hd := d (mix S y x) x (fun i hi => by simp [mix,hi])
    simp only [hd, hx, and_false, ite_false]

def clear (bad : B → (∀ i, Q i) → Prop) (S : Finset B) (x : ∀ i, Q i) : Prop :=
  ∀ b ∈ S, ¬ bad b x

lemma avoids_nn (hp : ∀ i, p i ∈ laws (Q i)) (bad : B → (∀ i, Q i) → Prop)
    (S : Finset B) : 0 ≤ prob p (clear bad S) := by
  exact prob_nn p hp _

lemma shadow (hp : ∀ i, p i ∈ laws (Q i)) (bad : B → (∀ i, Q i) → Prop)
    (uses : B → Finset I) (dep : ∀ b, Depends (uses b) (bad b))
    (b : B) (S : Finset B) :
    prob p (clear bad S) - prob p (clear bad (insert b S)) ≤
      prob p (bad b) * prob p (clear bad (S.filter fun c => ¬ ¬ Disjoint (uses b) (uses c))) := by
  let T := S.filter fun c => ¬ ¬ Disjoint (uses b) (uses c)
  have far : ∀ x y, (∀ i, i ∉ uses b → x i = y i) →
      (clear bad T x ↔ clear bad T y) := by
    intro x y agree
    unfold clear
    refine forall_congr' fun c => forall_congr' fun hc => not_congr (dep c _ _ ?_)
    have hd := not_not.mp (mem_filter.mp hc).2
    exact fun i hi => agree i (fun h => disjoint_left.mp hd h hi)
  rw [← factor p hp _ _ _ (dep b) far, prob, prob, prob, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have ins : clear bad (insert b S) x ↔ ¬ bad b x ∧ clear bad S x := by
    simp only [clear, forall_mem_insert]
  by_cases h : clear bad S x
  · have ht : clear bad T x := fun c hc => h c (mem_filter.mp hc).1
    by_cases e : bad b x <;> simp [ins,h,e,ht]
  · simp only [ins, h, and_false, ite_false, sub_zero]
    split
    · exact joint_pos p hp x
    · exact le_rfl

variable [Fintype B]

omit [Fintype I] in
lemma incident_weighted (q : B → ℝ) (nn : ∀ b, 0 ≤ q b) (uses : B → Finset I)
    {η : I → ℝ} (budget : ∀ i, (∑ c : B, if i ∈ uses c then q c else 0) ≤ η i)
    (b : B) (S : Finset B) :
    (∑ c ∈ S.filter (fun c => ¬ Disjoint (uses b) (uses c)), q c) ≤ ∑ i ∈ uses b, η i := by
  refine le_trans ?_ (sum_le_sum fun i (_ : i ∈ uses b) => budget i)
  rw [sum_comm]
  have h (c : B) (i : I) : 0 ≤ if i ∈ uses c then q c else 0 := ite_nonneg (nn c) le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.filter fun c => ¬ Disjoint (uses b) (uses c)))
    fun c _ _ => sum_nonneg fun i _ => h c i)
  refine sum_le_sum fun c hc => ?_
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp (mem_filter.mp hc).2
  simpa only [hj,ite_true] using single_le_sum (fun i _ => h c i) hi

theorem weighted_choices (hp : ∀ i, p i ∈ laws (Q i))
    (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I)
    (dep : ∀ b, Depends (uses b) (bad b)) (nonempty : ∀ b, (uses b).Nonempty)
    {η : I → ℝ} (small : ∀ i, η i ≤ 1/2)
    (budget : ∀ i, (∑ b : B, if i ∈ uses b then
      prob p (bad b) * exp (2 * ∑ i ∈ uses b, η i) else 0) ≤ η i) :
    ∃ x, 0 < joint p x ∧ ∀ b, ¬ bad b x := by
  let q b := prob p (bad b) * exp (2 * ∑ i ∈ uses b, η i)
  have nn (b) : 0 ≤ q b := mul_nonneg (prob_nn p hp _) (exp_pos _).le
  have ub (b) : 0 ≤ q b ∧ q b ≤ 1/2 := by
    obtain ⟨i,hi⟩ := nonempty b
    refine ⟨nn b, le_trans ?_ ((budget i).trans (small i))⟩
    have h (c : B) (_ : c ∈ univ) : 0 ≤ if i ∈ uses c then q c else 0 :=
      ite_nonneg (nn c) le_rfl
    simpa only [hi, ite_true] using single_le_sum h (mem_univ b)
  have paid (b : B) (S : Finset B) (_ : b ∉ S) :
      prob p (bad b) * exp (2 * ∑ c ∈ S.filter
        (fun c => ¬ Disjoint (uses b) (uses c)), q c) ≤ q b := by
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (incident_weighted q nn uses budget b S) (by norm_num)))
      (prob_nn p hp _)
  have empty : prob p (clear bad ∅) = 1 := by
    simpa [prob,clear] using joint_total p hp
  have pos := local_lemma (fun S => prob p (clear bad S)) (fun b => prob p (bad b)) q
    (fun b c => ¬ Disjoint (uses b) (uses c)) empty (avoids_nn p hp bad)
    (fun b => prob_nn p hp _) ub (by
      intro b S _
      convert! shadow p hp bad uses dep b S using 1
      congr 4) (by
      intro b S hb
      convert! paid b S hb using 1
      congr 5) univ
  unfold prob at pos
  obtain ⟨x,_,hx⟩ := positive_summand pos
  by_cases good : clear bad univ x
  · exact ⟨x, by simpa [good] using hx, fun b => good b (mem_univ _)⟩
  · simp [good] at hx

end VT73.Selection
end

end

section

/-! The exponential form of the fractional product inequality. -/

noncomputable section
open Finset Real VT73.Simplified VT73.Selection
open scoped Classical

namespace VT73.Sample

variable {I B J : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

lemma exp_line (a z : ℝ) : exp z * (1+a-z) ≤ exp a := by
  rw [show 1+a-z = a-z+1 by ring]
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (a-z)) (exp_pos z).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- The unused weight is at zero. The error of the tangent bound there is nonnegative. -/
theorem weighted_exp (S : Finset J) (c y : J → ℝ)
    (nn : ∀ j, 0 ≤ c j) (cap : ∑ j ∈ S, c j ≤ 1) :
    exp (∑ j ∈ S, c j*y j) ≤ 1 + ∑ j ∈ S, c j*(exp (y j)-1) := by
  let z := ∑ j ∈ S, c j*y j
  let d := 1 - exp z * (1-z)
  have hd : 0 ≤ d := sub_nonneg.mpr (by simpa using exp_line 0 z)
  have bound : exp z * z ≤ (∑ j ∈ S, c j*(exp (y j)-1)) + (∑ j ∈ S, c j)*d := by
    change exp z * (∑ j ∈ S, c j*y j) ≤ _
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nn j)
    unfold d
    linarith only [exp_line (y j) z]
  have h := mul_le_mul_of_nonneg_right cap hd
  change exp z ≤ _
  unfold d at bound h
  linarith only [bound,h]

def logMean (p : (i : I) → Q i → ℝ) (f : (∀ i, Q i) → ℝ) :=
  log (E p (fun x => exp (f x)))

lemma logMean_exp (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ) :
    exp (logMean p f) = E p (fun x => exp (f x)) := by
  exact exp_log (E_positive hp fun _ => exp_pos _)

lemma E_exp_sub (p : (i : I) → Q i → ℝ) (f : (∀ i, Q i) → ℝ) (d : ℝ) :
    E p (fun x => exp (f x - d)) = E p (fun x => exp (f x)) / exp d := by
  simp only [E, exp_sub, sum_div, mul_div_assoc]

lemma normalize (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ) :
    E p (fun x => exp (f x - logMean p f)) = 1 := by
  rw [E_exp_sub, ← logMean_exp hp f, div_self (exp_pos _).ne']

lemma constant_log (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ)
    (x : ∀ i, Q i) (h : ∀ y, f y = f x) : f x = logMean p f := by
  apply exp_injective
  rw [logMean_exp hp, ← E_const hp (exp (f x))]
  exact E_congr _ fun y => congrArg exp (h y).symm

variable [Fintype B] in
theorem local_exp (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset B)
    (c : B → ℝ) (f : B → (∀ i, Q i) → ℝ)
    (nn : ∀ b, 0 ≤ c b) (cap : ∑ b ∈ S, c b ≤ 1)
    (off : ∀ b ∉ S, ∀ x, f b x = logMean p (f b)) :
    E p (fun x => exp (∑ b, c b * f b x)) ≤
      exp (∑ b, c b * logMean p (f b)) := by
  let z x b := f b x - logMean p (f b)
  have eq (x) :
      (∑ b, c b * f b x) - (∑ b, c b * logMean p (f b)) = ∑ b ∈ S, c b * z x b := by
    simp only [z, mul_sub, ← sum_sub_distrib]
    exact (sum_subset (subset_univ S) fun b _ hb => by rw [off b hb x, sub_self]).symm
  rw [← div_le_one (exp_pos _), ← E_exp_sub]
  calc
    _ ≤ E p (fun x => 1 + ∑ b ∈ S, c b * (exp (z x b) - 1)) := by
      apply E_le hp
      intro x
      rw [eq]
      exact weighted_exp _ c _ nn cap
    _ = 1 := by
      rw [E_add, E_const hp, E_sum]
      refine add_eq_left.mpr (sum_eq_zero fun b _ => ?_)
      rw [E_mul, E_sub, E_const hp]
      exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (normalize hp (f b)))

def reduce (p : (i : I) → Q i → ℝ) (k : I) (f : (∀ i, Q i) → ℝ) (x : ∀ i, Q i) :=
  logMean p fun y => f (mix {k} y x)

lemma reduce_reads {f : (∀ i, Q i) → ℝ} {S : Finset I} (h : Reads S f) (k : I) :
    Reads (S.erase k) (reduce p k f) := by
  intro x y agree
  have r : Reads S (fun z => exp (f z)) := fun a b eq => congrArg exp (h a b eq)
  exact congrArg log (redraw_reads p r k x y agree)

lemma reduce_log (hp : ∀ i, p i ∈ laws (Q i)) (k : I) (f : (∀ i, Q i) → ℝ) :
    logMean p (reduce p k f) = logMean p f := by
  unfold logMean
  exact congrArg log ((E_congr p (g := redraw p {k} (fun x => exp (f x)))
    fun x => logMean_exp hp (fun y => f (mix {k} y x))).trans (redraw_E hp _ _))

variable [Fintype B]

theorem eliminate (hp : ∀ i, p i ∈ laws (Q i)) (k : I) (uses : B → Finset I)
    (c : B → ℝ) (f : B → (∀ i, Q i) → ℝ) (dep : ∀ b, Reads (uses b) (f b))
    (nn : ∀ b, 0 ≤ c b) (cap : ∑ b ∈ univ.filter (fun b => k ∈ uses b), c b ≤ 1) :
    E p (fun x => exp (∑ b, c b * f b x)) ≤
      E p (fun x => exp (∑ b, c b * reduce p k (f b) x)) := by
  rw [← redraw_E hp {k} (fun x => exp (∑ b, c b * f b x))]
  apply E_le hp
  intro x
  apply local_exp hp _ c (fun b y => f b (mix {k} y x)) nn cap
  intro b hb y
  simp only [mem_filter, mem_univ, true_and] at hb
  apply constant_log hp (fun z => f b (mix {k} z x)) y
  intro z
  apply dep b
  intro i hi
  have h : i ≠ k := fun e => hb (e ▸ hi)
  simp [mix,h]

/-- Eliminate the variables in U one at a time. The coefficient budget is
unchanged at every coordinate that is still present. -/
theorem fractional (hp : ∀ i, p i ∈ laws (Q i)) (uses : B → Finset I)
    (c : B → ℝ) (f : B → (∀ i, Q i) → ℝ) (dep : ∀ b, Reads (uses b) (f b))
    (nn : ∀ b, 0 ≤ c b)
    (cap : ∀ k, ∑ b ∈ univ.filter (fun b => k ∈ uses b), c b ≤ 1) :
    E p (fun x => exp (∑ b, c b * f b x)) ≤ exp (∑ b, c b * logMean p (f b)) := by
  suffices aux : ∀ (U : Finset I) (g : B → (∀ i, Q i) → ℝ),
      (∀ b, Reads (uses b ∩ U) (g b)) →
      E p (fun x => exp (∑ b, c b * g b x)) ≤ exp (∑ b, c b * logMean p (g b)) by
    exact aux univ f (by simpa using dep)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro g r
    apply local_exp hp ∅ c g nn (by simp)
    exact fun b _ x => constant_log hp _ x (fun y => r b y x (by simp))
  | @insert k U hk ih =>
    intro g r
    have h := eliminate hp k _ c g r nn (by simpa using cap k)
    have cut (b : B) : Reads (uses b ∩ U) (reduce p k (g b)) := by
      have eq : (uses b ∩ insert k U).erase k = uses b ∩ U := by
        ext j
        by_cases h : j = k <;> simp [h,hk]
      rw [← eq]
      exact reduce_reads (r b) k
    exact h.trans (by simpa only [reduce_log hp] using ih _ cut)

end VT73.Sample
end

end

section

/-! Two-sided exponential tails for weighted tests with bounded load per coordinate. -/

noncomputable section
open Finset Real VT73.Simplified VT73.Selection
open scoped Classical

namespace VT73.Sample

variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

lemma exp_quad {x : ℝ} (small : |x| ≤ 1) : exp x ≤ 1 + x + x^2 := by
  linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le small)).2]

lemma exp_shift (v : ℝ) : exp v ≤ 1 + v + |v| * (exp |v| - 1) := by
  have h : exp v ≤ 1 + v + v * (exp v - 1) := by
    have hv := exp_line 0 v
    rw [exp_zero] at hv
    linarith only [hv]
  rcases le_total 0 v with pos | neg
  · rwa [abs_of_nonneg pos]
  rw [abs_of_nonpos neg]
  apply h.trans
  have hs : 1 - exp v ≤ exp (-v) - 1 := by
    linarith only [add_one_le_exp v, add_one_le_exp (-v)]
  linarith only [mul_le_mul_of_nonneg_left hs (neg_nonneg.mpr neg)]

structure Tests (Q : I → Type*) (B : Type*) where
  use : B → Finset I
  obs : B → (∀ i, Q i) → ℝ
  binary : ∀ b x, obs b x = 0 ∨ obs b x = 1
  reads : ∀ b, Reads (use b) (obs b)
namespace Tests
variable (D : Tests Q B) [Fintype B]
def total (a : B → ℝ) (x : ∀ i, Q i) := ∑ b, a b * D.obs b x
def mass (p : (i : I) → Q i → ℝ) (a : B → ℝ) := ∑ b, |a b| * E p (D.obs b)
def load (a : B → ℝ) (i : I) := ∑ b ∈ univ.filter (fun b => i ∈ D.use b), |a b|
def err (p : (i : I) → Q i → ℝ) (a : B → ℝ) (x : ∀ i, Q i) := D.total a x - E p (D.total a)
omit [Fintype I] [Fintype B] [∀ i, Fintype (Q i)] in
lemma nonnegative (b : B) (x : ∀ i, Q i) : 0 ≤ D.obs b x := by
  rcases D.binary b x with h | h <;> simp [h]

omit [Fintype B] in
lemma prob_le (hp : ∀ i, p i ∈ laws (Q i)) (b : B) :
    0 ≤ E p (D.obs b) ∧ E p (D.obs b) ≤ 1 := by
  refine ⟨E_nn hp (D.nonnegative b), (E_le hp ?_).trans_eq (E_const hp 1)⟩
  intro x
  rcases D.binary b x with h | h <;> simp [h]

lemma mass_nn (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) : 0 ≤ D.mass p a := by
  exact sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (D.prob_le hp b).1

lemma total_E (p : (i : I) → Q i → ℝ) (a : B → ℝ) :
    E p (D.total a) = ∑ b, a b * E p (D.obs b) := by
  unfold total
  rw [E_sum]
  exact sum_congr rfl fun b _ => E_mul p _ _

lemma err_eq (p : (i : I) → Q i → ℝ) (a : B → ℝ) (x : ∀ i, Q i) :
    D.err p a x = ∑ b, a b * (D.obs b x - E p (D.obs b)) := by
  rw [err, D.total_E, total, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (mul_sub ..).symm

omit [Fintype B] in
private lemma binary_log (hp : ∀ i, p i ∈ laws (Q i)) (b : B) {v d : ℝ}
    (bound : exp v ≤ 1 + v + d) :
    logMean p (fun x => v * D.obs b x) ≤ (v+d) * E p (D.obs b) := by
  have step : E p (fun x => exp (v * D.obs b x)) ≤
      E p (fun x => 1 + (v+d)*D.obs b x) := by
    apply E_le hp
    intro x
    rcases D.binary b x with h | h
    · simp [h]
    · simpa only [h, mul_one, ← add_assoc] using bound
  rw [E_add, E_const hp, E_mul] at step
  refine (log_le_sub_one_of_pos (E_positive hp fun x => exp_pos (v * D.obs b x))).trans ?_
  linarith only [step]

omit [Fintype B] in
lemma obs_log (hp : ∀ i, p i ∈ laws (Q i)) (b : B) {v : ℝ} (small : |v| ≤ 1) :
    logMean p (fun x => v * D.obs b x) ≤ (v+v^2) * E p (D.obs b) := by
  exact D.binary_log hp b (exp_quad small)

omit [Fintype B] in
lemma obs_log_all (hp : ∀ i, p i ∈ laws (Q i)) (b : B) (v : ℝ) :
    logMean p (fun x => v * D.obs b x) ≤ (v+|v| * (exp |v|-1)) * E p (D.obs b) := by
  exact D.binary_log hp b (exp_shift _)

/-- Split each signed weight into its fractional load and a signed argument
of fixed magnitude. Both exponential estimates then use the same calculation. -/
private lemma moment_of_bound (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H t K : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H)
    (bound : ∀ v : ℝ, |v| = |t| * H → exp v ≤ 1 + v + H*K) :
    E p (fun x => exp (t * D.err p a x)) ≤ exp (K * D.mass p a) := by
  let c b := |a b| / H
  let v b := if 0 ≤ a b then t*H else -(t*H)
  let f b x := v b * D.obs b x
  have size (b) : |v b| = |t| * H := by
    unfold v
    split <;> simp [abs_mul,abs_of_pos pos]
  have factor (b) : c b * v b = t * a b := by
    unfold c v
    split
    · rename_i h
      rw [abs_of_nonneg h]
      field_simp
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      field_simp
  have cn (b) : 0 ≤ c b := div_nonneg (abs_nonneg _) pos.le
  have dep (b) : Reads (D.use b) (f b) := fun x y eq => congrArg (v b * ·) (D.reads b x y eq)
  have budget (i) : ∑ b ∈ univ.filter (fun b => i ∈ D.use b), c b ≤ 1 := by
    unfold c
    rw [← sum_div]
    exact (div_le_one pos).mpr (cap i)
  have point (x) : t * D.total a x = ∑ b, c b * f b x := by
    simp only [total, mul_sum, f, ← mul_assoc, factor]
  have raw : E p (fun x => exp (t * D.total a x)) ≤
      exp (K * D.mass p a + t * E p (D.total a)) := by
    simp only [point]
    refine (fractional hp _ c f dep cn budget).trans (exp_le_exp.mpr ?_)
    rw [D.total_E, mass, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    refine (mul_le_mul_of_nonneg_left (D.binary_log hp b (bound _ (size b))) (cn b)).trans_eq ?_
    rw [← mul_assoc, mul_add, factor, ← mul_assoc, show c b * H = |a b| by
      exact div_mul_cancel₀ _ pos.ne']
    ring
  simp only [err, mul_sub]
  rw [E_exp_sub, div_le_iff₀ (exp_pos _), ← exp_add]
  exact raw

theorem moment (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H t : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (small : |t| ≤ 1/H) :
    E p (fun x => exp (t * D.err p a x)) ≤ exp (t^2 * H * D.mass p a) := by
  refine D.moment_of_bound hp a pos cap fun v hv => ?_
  have le : |v| ≤ 1 := hv.trans_le ((le_div_iff₀ pos).mp small)
  refine (exp_quad le).trans_eq ?_
  rw [← sq_abs v,hv,mul_pow,sq_abs]
  ring

theorem moment_all (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H t : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) :
    E p (fun x => exp (t * D.err p a x)) ≤ exp (|t| * (exp (|t| * H)-1) * D.mass p a) := by
  refine D.moment_of_bound hp a pos cap fun v hv => ?_
  refine (exp_shift v).trans_eq ?_
  rw [hv]
  ring

end Tests

lemma exp_markov (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ)
    {t u : ℝ} (tn : 0 ≤ t) :
    prob p (fun x => u ≤ |f x|) * exp (t*u) ≤
      E p (fun x => exp (t*f x)) + E p (fun x => exp (-t*f x)) := by
  rw [prob_E,mul_comm,← E_mul,← E_add]
  apply E_le hp
  intro x
  by_cases h : u ≤ |f x|
  · simp only [h,ite_true,mul_one]
    have h' := exp_le_exp.mpr (mul_le_mul_of_nonneg_left h tn)
    rcases le_total 0 (f x) with hx | hx
    · rw [abs_of_nonneg hx] at h'
      exact h'.trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul] at h'
      exact h'.trans (le_add_of_nonneg_left (exp_pos _).le)
  · simp only [h,ite_false,mul_zero]
    exact add_nonneg (exp_pos _).le (exp_pos _).le

private lemma two_tails (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ)
    {t L : ℝ} (tn : 0 ≤ t) (u : ℝ)
    (mgf : ∀ r : ℝ, |r| = t → E p (fun x => exp (r * f x)) ≤ exp L) :
    prob p (fun x => u ≤ |f x|) ≤ 2 * exp (L - t*u) := by
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), two_mul]
  exact (exp_markov hp f tn).trans
    (add_le_add (mgf t (abs_of_nonneg tn)) (mgf (-t) (by rw [abs_neg,abs_of_nonneg tn])))

namespace Tests
variable (D : Tests Q B) [Fintype B]

theorem chernoff (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H t : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (tn : 0 ≤ t) (small : t ≤ 1/H)
    (u : ℝ) :
    prob p (fun x => u ≤ |D.err p a x|) ≤ 2 * exp (t^2 * H * D.mass p a - t*u) := by
  apply two_tails hp (D.err p a) tn
  intro r hr
  rw [← hr, sq_abs]
  exact D.moment hp a pos cap (hr.trans_le small)

theorem concentration (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H u : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (up : 0 < u) :
    prob p (fun x => u ≤ |D.err p a x|) ≤ 2 * exp (-u^2 / (4*H*(D.mass p a + u))) := by
  let M := D.mass p a
  have mn : 0 ≤ M := D.mass_nn hp a
  let t := u/(2*H*(M+u))
  have tp : 0 < t := by unfold t; positivity
  have eq : t*H*(M+u) = u/2 := by
    have : 0 < M+u := by positivity
    unfold t
    field_simp
  have small : t ≤ 1/H := by
    rw [le_div_iff₀ pos]
    apply le_of_mul_le_mul_right _ (show 0 < M+u by positivity)
    rw [eq, one_mul]
    linarith only [mn,up]
  refine (D.chernoff hp a pos cap tp.le small u).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  calc
    _ ≤ t^2 * H * (M+u) - t*u := by
      have h : t^2*H*M ≤ t^2*H*(M+u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right up.le) (by positivity)
      change t^2*H*M - t*u ≤ _
      linarith only [h]
    _ = -u^2 / (4*H*(M+u)) := by
      rw [show t^2 * H * (M+u) = t * (t*H*(M+u)) by ring, eq]
      have : 0 < M+u := by positivity
      unfold t
      field_simp
      ring

end Tests

lemma log_slope {M u : ℝ} (mp : 0 < M) (up : 0 < u) :
    u/(M+u) ≤ log (1+u/M) := by
  apply le_trans _ (one_sub_inv_le_log_of_pos (show 0 < 1+u/M by positivity))
  have s : 0 < M+u := by positivity
  rw [show 1+u/M = (M+u)/M by field_simp]
  rw [inv_div]
  exact le_of_eq (by field_simp; ring)

lemma moment_slope {M u H : ℝ} (mp : 0 < M) (up : 0 < u) (hp : 0 < H) :
    let t := log (1+u/M) / (2*H)
    t*(exp (t*H)-1)*M - t*u ≤ -(u/(4*H))*log (1+u/M) := by
  let r := 1+u/M
  have rp : 0 < r := by unfold r; positivity
  have big : 1 < r := lt_add_of_pos_right 1 (div_pos up mp)
  let t := log r / (2*H)
  have tn : 0 ≤ t := div_nonneg (log_nonneg big.le) (by positivity)
  have h : exp (t*H) = √r := by
    rw [show t*H = log r / 2 by unfold t; field_simp,exp_half,exp_log rp]
  have b : (exp (t*H)-1)*M ≤ u/2 := by
    rw [h]
    have half : √r - 1 ≤ u/M/2 := by
      have hsq : (√r)^2 = 1+u/M := sq_sqrt rp.le
      nlinarith only [hsq,sq_nonneg (√r - 1)]
    exact (mul_le_mul_of_nonneg_right half mp.le).trans_eq (by field_simp)
  change t * (exp (t*H)-1)*M - t*u ≤ -(u/(4*H))*log r
  have less := mul_le_mul_of_nonneg_left b tn
  rw [show -(u/(4*H))*log r = t*(u/2) - t*u by unfold t; ring]
  linarith only [less]

namespace Tests

lemma log_to_quadratic {H M u : ℝ} (pos : 0 < H) (mp : 0 < M) (up : 0 < u) :
    2 * exp (-(u/(4*H))*log (1+u/M)) ≤ 2 * exp (-u^2/(4*H*(M+u))) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  calc
    _ ≤ -(u/(4*H)) * (u/(M+u)) :=
      mul_le_mul_of_nonpos_left (log_slope mp up) (neg_nonpos.mpr (by positivity))
    _ = _ := by field_simp

variable (D : Tests Q B) [Fintype B]

theorem log_with_cap (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H M u : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (up : 0 < u)
    (mp : 0 < M) (mass : D.mass p a ≤ M) :
    prob p (fun x => u ≤ |D.err p a x|) ≤
      2 * exp (-(u/(4*H))*log (1+u/M)) := by
  let t := log (1+u/M) / (2*H)
  have tn : 0 ≤ t := div_nonneg (log_nonneg (le_add_of_nonneg_right
    (div_nonneg up.le mp.le))) (by positivity)
  suffices tail : prob p (fun x => u ≤ |D.err p a x|) ≤
      2 * exp (t*(exp (t*H)-1)*M - t*u) from
    tail.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (moment_slope mp up pos)) (by norm_num))
  apply two_tails hp (D.err p a) tn
  intro r hr
  refine (D.moment_all hp a (t := r) pos cap).trans (exp_le_exp.mpr ?_)
  rw [hr]
  refine mul_le_mul_of_nonneg_left mass (mul_nonneg tn (sub_nonneg.mpr ?_))
  exact one_le_exp_iff.mpr (mul_nonneg tn pos.le)

end Tests
end VT73.Sample

namespace VT73.Nine
open VT73.Sample

lemma quadratic_exponent {e c K H : ℝ} (ep : 0 < e) (cp : 0 < c)
    (hp : 0 < H) (small : c*e ≤ 1) (two : 2 ≤ K) :
    let u := c*e*(K-1);
    -(u^2)/(4*H*(K+u)) ≤ -(c^2*e^2*K)/(32*H) := by
  let u := c*e*(K-1)
  have kp : 0 < K := by linarith only [two]
  have k1 : 0 < K-1 := by linarith only [two]
  have up : 0 < u := mul_pos (mul_pos cp ep) k1
  have hu : u ≤ K := (mul_le_mul_of_nonneg_right small k1.le).trans
    (by linarith only)
  have lo : c*e*(K/2) ≤ u :=
    mul_le_mul_of_nonneg_left (by linarith only [two]) (mul_pos cp ep).le
  have sq : (c*e*(K/2))^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) lo 2
  change -(u^2)/(4*H*(K+u)) ≤ _
  rw [neg_div, neg_div, neg_le_neg_iff]
  calc
    _ = (c*e*(K/2))^2 / (4*H*(K+K)) := by field_simp; ring
    _ ≤ _ := div_le_div₀ (sq_nonneg _) sq (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity))

variable {T I J : Type*} [Fintype T] [Fintype I] [Fintype J] {Q : T → Type*}
  [∀ i, Fintype (Q i)] {p : (i : T) → Q i → ℝ}

theorem one_pattern (Z : Tests Q I) (hp : ∀ i, p i ∈ laws (Q i)) (a : I → ℝ)
    {Λ e c K : ℝ} (lp : 0 < Λ) (large : 0 < log Λ) (ep : 0 < e) (cp : 0 < c)
    (small : c*e ≤ 1) (two : 2 ≤ K)
    (cap : ∀ t, Z.load a t ≤ e^2/log Λ) (mass : Z.mass p a ≤ K) :
    prob p (fun x => c*e*(K-1) ≤ |Z.err p a x|) ≤ 2*Λ^(-(c^2*K/32)) := by
  have pos : 0 < e^2 / log Λ := by positivity
  have kp : 0 < K := by linarith only [two]
  have up : 0 < c*e*(K-1) := mul_pos (mul_pos cp ep) (by linarith only [two])
  refine ((Z.log_with_cap hp a pos cap up kp mass).trans
    (Tests.log_to_quadratic pos kp up)).trans ?_
  rw [rpow_def_of_pos lp]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  refine (quadratic_exponent ep cp pos small two).trans_eq ?_
  field_simp

theorem sublist (Z : Tests Q I) (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset T)
    (Jx : (∀ i, Q i) → J) (a : J → I → ℝ)
    (sel : ∀ x y, (∀ i ∈ S, x i = y i) → Jx x = Jx y)
    (sep : ∀ b i, i ∈ Z.use b → i ∉ S)
    {Λ e c K : ℝ} (lp : 0 < Λ) (large : 0 < log Λ) (ep : 0 < e) (cp : 0 < c)
    (small : c*e ≤ 1) (two : 2 ≤ K)
    (cap : ∀ j t, Z.load (a j) t ≤ e^2/log Λ) (mass : ∀ j, Z.mass p (a j) ≤ K) :
    prob p (fun x => c*e*(K-1) ≤ |Z.err p (a (Jx x)) x|) ≤ 2*Λ^(-(c^2*K/32)) := by
  refine conditional hp S Jx sel
    (fun j x => c*e*(K-1) ≤ |Z.err p (a j) x|) ?_
    (fun j => one_pattern Z hp (a j) lp large ep cp small two (cap j) (mass j))
  intro j x y agree
  have h (b) : Z.obs b x = Z.obs b y :=
    Z.reads b x y (fun i hi => agree i (sep b i hi))
  simp only [Tests.err, Tests.total, h]

end VT73.Nine

end

end

section

/-! Certificates which can be collected before applying the local lemma. -/

noncomputable section
open Finset Real VT73.Simplified VT73.Selection
open scoped Classical

namespace VT73.Nine

variable {T : Type} [Fintype T] {Q : T → Type} [∀ i, Fintype (Q i)]
def Guaranteed (p : (i : T) → Q i → ℝ) (η : T → ℝ) (cost : T → ℝ)
    (good : (∀ i, Q i) → Prop) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (U : B → Finset T) (F : B → (∀ i, Q i) → Prop),
    (∀ b, Depends (U b) (F b)) ∧ (∀ b, (U b).Nonempty) ∧
    (∀ t, (∑ b, if t ∈ U b then prob p (F b) * exp (2 * ∑ j ∈ U b, η j) else 0)
      ≤ cost t) ∧ ∀ x, (∀ b, ¬ F b x) → good x
namespace Guaranteed
variable {p : (i : T) → Q i → ℝ} {η c d : T → ℝ} {P R : (∀ i, Q i) → Prop}

lemma weaken (h : Guaranteed p η c P) (pay : ∀ i, c i ≤ d i) (imp : ∀ x, P x → R x) :
    Guaranteed p η d R := by
  obtain ⟨B,fb,U,F,dep,ne,cost,sound⟩ := h
  exact ⟨B,fb,U,F,dep,ne,fun i => (cost i).trans (pay i),
    fun x clear => imp x (sound x clear)⟩

theorem combine (h : Guaranteed p η c P) (g : Guaranteed p η d R) :
    Guaranteed p η (fun i => c i + d i) (fun x => P x ∧ R x) := by
  obtain ⟨B,fb,U,F,dep,ne,cost,sound⟩ := h
  obtain ⟨C,fc,V,G,dep',ne',cost',sound'⟩ := g
  refine ⟨B ⊕ C, inferInstance, Sum.elim U V, Sum.elim F G, ?_, ?_, ?_, ?_⟩
  · exact Sum.rec dep dep'
  · exact Sum.rec ne ne'
  · intro i
    rw [Fintype.sum_sum_type]
    exact add_le_add (cost i) (cost' i)
  · intro x clear
    exact ⟨sound x (fun b => clear (.inl b)), sound' x (fun c => clear (.inr c))⟩

theorem family {K : Type*} (S : Finset K) (pay : K → T → ℝ) (good : K → (∀ i, Q i) → Prop)
    (h : ∀ j, Guaranteed p η (pay j) (good j)) :
    Guaranteed p η (fun i => ∑ j ∈ S, pay j i) (fun x => ∀ j ∈ S, good j x) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim,
      fun b => b.elim, fun b => b.elim, ?_, ?_⟩
    · simp
    · simp
  | @insert j S hj ih =>
    simpa only [sum_insert hj, forall_mem_insert] using (h j).combine ih

end Guaranteed

variable {B : Type} [Fintype B] {p : (i : T) → Q i → ℝ}

/-- An event of probability less than one which reads no coordinates
is false on every draw. Drop these events from the certificate. -/
theorem Guaranteed.allow_empty (hp : ∀ t, p t ∈ laws (Q t)) (η c : T → ℝ)
    (U : B → Finset T) (F : B → (∀ i, Q i) → Prop)
    (dep : ∀ b, Depends (U b) (F b))
    (rare : ∀ b, prob p (F b) < 1)
    (pay : ∀ t, (∑ b, if t ∈ U b then prob p (F b) * exp (2 * ∑ j ∈ U b, η j) else 0)
      ≤ c t) : Guaranteed p η c (fun x => ∀ b, ¬ F b x) := by
  let S := univ.filter fun b => (U b).Nonempty
  refine ⟨↥S, inferInstance, fun b => U b, fun b => F b,
    fun b => dep _, fun b => (mem_filter.mp b.2).2, ?_, ?_⟩
  · intro t
    refine le_trans ?_ (pay t)
    let bill b := if t ∈ U b then prob p (F b) * exp (2 * ∑ j ∈ U b, η j) else 0
    change ∑ b : S, bill b ≤ ∑ b, bill b
    rw [← sum_subtype S (fun _ => Iff.rfl) bill]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
      ite_nonneg (mul_nonneg (prob_nn p hp _) (exp_pos _).le) le_rfl
  · intro x ok b hx
    by_cases h : (U b).Nonempty
    · exact ok ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩⟩ hx
    have always (y) : F b y := (dep b x y fun i hi => (h ⟨i,hi⟩).elim).mp hx
    have h1 : prob p (F b) = 1 := by
      simpa [prob,always] using joint_total p hp
    exact (ne_of_lt (rare b)) h1

end VT73.Nine
end

end

section

/-! Local tests on the rows of a regular graph. -/

noncomputable section
open Finset Real
open scoped Classical
open VT73.Simplified VT73.Selection

namespace VT73.Ten.Layers
open SimpleGraph VT73.Orientation

variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}
def fiber (key : V → I) (i : I) := univ.filter fun y => key y = i
def nbr (Γ : SimpleGraph V) (x : V) := univ.filter (Γ.Adj x)
def support (Γ : SimpleGraph V) (key : V → I) (x : V) := (nbr Γ x).image key

lemma mem_support {x : V} {i : I} :
    i ∈ support Γ key x ↔ ∃ y, Γ.Adj x y ∧ key y = i := by
  simp [support,nbr]

lemma neighbors (reg : Regular Γ d) (x : V) : (nbr Γ x).card = d := by
  have e : (nbr Γ x : Set V) = Γ.neighborSet x := by
    ext y
    simp [nbr]
  rw [← reg x, ← e, Set.ncard_coe_finset]

lemma support_size (reg : Regular Γ d) (key : V → I) (x : V) :
    (support Γ key x).card ≤ d := by
  exact card_image_le.trans_eq (neighbors reg x)

lemma support_live (reg : Regular Γ d) (dp : 0 < d) (key : V → I) (x : V) :
    (support Γ key x).Nonempty := by
  exact (card_pos.mp (dp.trans_eq (neighbors reg x).symm)).image key

lemma support_through (reg : Regular Γ d) (bound : ∀ i, (fiber key i).card ≤ m) (i : I) :
    (univ.filter fun x => i ∈ support Γ key x).card ≤ m*d := by
  have sub : (univ.filter fun x => i ∈ support Γ key x) ⊆
      (fiber key i).biUnion (nbr Γ) := by
    intro x hx
    obtain ⟨y,hxy,rfl⟩ := mem_support.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,hxy.symm⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [neighbors reg, sum_const, smul_eq_mul] using
    (Nat.mul_le_mul_right d (bound i))

end VT73.Ten.Layers

namespace VT73.Sample

variable {I : Type*} {B : Type} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}
def fee (p : (i : I) → Q i → ℝ) (η : ℝ) (S : Finset I) (F : (∀ i, Q i) → Prop) :=
  prob p F * exp (2*η*S.card)
def bill (p : (i : I) → Q i → ℝ) (η : ℝ) [Fintype B] (U : B → Finset I)
    (F : B → (∀ i, Q i) → Prop) (i : I) :=
  ∑ b, if i ∈ U b then fee p η (U b) (F b) else 0
def Ensures (p : (i : I) → Q i → ℝ) (η : ℝ) (cost : I → ℝ)
    (P : (∀ i, Q i) → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (U : J → Finset I) (F : J → (∀ i, Q i) → Prop),
    (∀ j, Depends (U j) (F j)) ∧ (∀ j, (U j).Nonempty) ∧
    (∀ i, bill p η U F i ≤ cost i) ∧ ∀ x, (∀ j, ¬ F j x) → P x
namespace Ensures
variable {η : ℝ} {c d : I → ℝ} {P R : (∀ i, Q i) → Prop}

lemma weaken (h : Ensures p η c P) (pay : ∀ i, c i ≤ d i) (imp : ∀ x, P x → R x) :
    Ensures p η d R := by
  obtain ⟨B,fb,U,F,dep,ne,cost,sound⟩ := h
  exact ⟨B,fb,U,F,dep,ne,fun i => (cost i).trans (pay i),
    fun x clear => imp x (sound x clear)⟩

theorem combine (h : Ensures p η c P) (g : Ensures p η d R) :
    Ensures p η (fun i => c i + d i) (fun x => P x ∧ R x) := by
  obtain ⟨B,fb,U,F,dep,ne,cost,sound⟩ := h
  obtain ⟨C,fc,V,G,dep',ne',cost',sound'⟩ := g
  refine ⟨B ⊕ C, inferInstance, Sum.elim U V, Sum.elim F G, ?_, ?_, ?_, ?_⟩
  · exact Sum.rec dep dep'
  · exact Sum.rec ne ne'
  · intro i
    rw [bill,Fintype.sum_sum_type]
    exact add_le_add (cost i) (cost' i)
  · intro x clear
    exact ⟨sound x (fun b => clear (.inl b)), sound' x (fun c => clear (.inr c))⟩

theorem all {K : Type*} (S : Finset K) (pay : K → I → ℝ) (good : K → (∀ i, Q i) → Prop)
    (h : ∀ j, Ensures p η (pay j) (good j)) :
    Ensures p η (fun i => ∑ j ∈ S, pay j i) (fun x => ∀ j ∈ S, good j x) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim,
      fun b => b.elim, fun b => b.elim, ?_, ?_⟩
    · simp [bill]
    · simp
  | @insert j S hj ih =>
    simpa only [sum_insert hj, forall_mem_insert] using (h j).combine ih

end Ensures
end VT73.Sample

namespace VT73.Ten.Layers

open SimpleGraph VT73.Orientation VT73.Selection VT73.Simplified
variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}
variable {Q : I → Type} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ} {T : VT73.Sample.Tests Q V} {a : ℝ}
  {x : V}
def Local (T : VT73.Sample.Tests Q V) (key : V → I) := ∀ x, T.use x = {key x}

lemma mass_le_one (hp : ∀ i, p i ∈ laws (Q i)) (T : VT73.Sample.Tests Q V)
    (R : Weight V) (x : V) : T.mass p (R.w x) ≤ 1 := by
  let q (y : V) := VT73.Sample.E p (T.obs y)
  have uq : Weight.UnitRange q := T.prob_le hp
  have eq : T.mass p (R.w x) = R.avg q x :=
    sum_congr rfl fun y _ => congrArg (· * q y) (abs_of_nonneg (R.nn x y))
  exact eq.trans_le (R.avg_unit uq x).2

omit [Fintype I] [∀ i, Fintype (Q i)] in
lemma Local.load (l : Local T key) (bound : ∀ i, (fiber key i).card ≤ m)
    (an : 0 ≤ a) (cap : ∀ x y, R.w x y ≤ a) (x : V) (i : I) :
    T.load (R.w x) i ≤ m*a := by
  have h : (univ.filter fun y => i ∈ T.use y) = fiber key i := by
    ext y
    simp [l y,fiber,eq_comm]
  unfold VT73.Sample.Tests.load
  rw [h]
  calc
    _ ≤ ∑ _ ∈ fiber key i, a := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_of_nonneg (R.nn x y)]
      exact cap _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound i)) an

lemma Local.dep (l : Local T key) (w : VT73.Metric.OnGraph Γ R)
    (x : V) (u : ℝ) (p : (i : I) → Q i → ℝ) :
    Depends (support Γ key x) (fun s => u ≤ |T.err p (R.w x) s|) := by
  intro s t agree
  have eq : T.total (R.w x) s = T.total (R.w x) t := by
    refine sum_congr rfl fun y _ => ?_
    by_cases e : Γ.Adj x y
    · refine congrArg (R.w x y * ·) (T.reads y s t ?_)
      intro i hi
      rw [l y,mem_singleton] at hi
      exact agree i (mem_support.mpr ⟨y,e,hi.symm⟩)
    · simp [w x y e]
  simp only [VT73.Sample.Tests.err,eq]

theorem row_tail (hp : ∀ i, p i ∈ laws (Q i)) (T : VT73.Sample.Tests Q V)
    (R : Weight V) (x : V) (pos : 0 < H) (bound : ∀ i, T.load (R.w x) i ≤ H)
    (up : 0 < u) (us : u ≤ 1) (lp : 0 ≤ Λ) (room : 8*Λ*H ≤ u^2) :
    prob p (fun s => u ≤ |T.err p (R.w x) s|) ≤ 2 * exp (-Λ) := by
  refine (T.concentration hp _ pos bound up).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  have nn := T.mass_nn hp (R.w x)
  have h : T.mass p (R.w x) + u ≤ 2 := by linarith only [mass_le_one hp T R x,us]
  rw [neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  calc
    _ = (4*Λ*H) * (T.mass p (R.w x) + u) := by ring
    _ ≤ (4*Λ*H) * 2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by linarith only [room]

open VT73.Sample

def rowBill (m d : ℕ) (Λ : ℝ) := ((m:ℝ)*d) * (2*exp (-Λ) * exp 1)
structure Tolerance (d : ℕ) (H u η Λ : ℝ) : Prop where
  dp : 0 < d
  hp : 0 < H
  up : 0 < u
  us : u ≤ 1
  lp : 0 ≤ Λ
  en : 0 ≤ η
  scale : 8*Λ*H ≤ u^2
  cheap : 2*η*d ≤ 1

theorem local_rows (tol : Tolerance d H u η Λ)
    (hp : ∀ i, p i ∈ laws (Q i)) (reg : Regular Γ d) (w : VT73.Metric.OnGraph Γ R)
    (bound : ∀ i, (fiber key i).card ≤ m) (l : Local T key)
    (loads : ∀ x i, T.load (R.w x) i ≤ H) :
    Ensures p η (fun _ => rowBill m d Λ)
      (fun s => ∀ x, |T.err p (R.w x) s| < u) := by
  let F (x : V) := fun s => u ≤ |T.err p (R.w x) s|
  refine ⟨V,inferInstance,support Γ key,F,fun x => l.dep w x u p,
    support_live reg tol.dp key,?_,fun s no x => lt_of_not_ge (no x)⟩
  intro i
  unfold bill
  rw [← sum_filter]
  let S := univ.filter fun x => i ∈ support Γ key x
  calc
    _ ≤ ∑ _ ∈ S, 2 * exp (-Λ) * exp 1 := by
      refine sum_le_sum fun x _ => ?_
      have h := row_tail hp T R x tol.hp (loads x) tol.up tol.us tol.lp tol.scale
      have e : 2*η*(support Γ key x).card ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (support_size reg key x))
          (mul_nonneg (by norm_num) tol.en)).trans tol.cheap
      exact mul_le_mul h (exp_le_exp.mpr e) (exp_pos _).le (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,rowBill]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change (S.card : ℝ) ≤ _
      exact_mod_cast support_through reg bound i

theorem local_family [Fintype C] (tol : Tolerance d H u η Λ)
    (hp : ∀ i, p i ∈ laws (Q i)) (reg : Regular Γ d) (w : VT73.Metric.OnGraph Γ R)
    (bound : ∀ i, (fiber key i).card ≤ m) (tests : C → VT73.Sample.Tests Q V)
    (l : ∀ c, Local (tests c) key) (an : 0 ≤ a)
    (cap : ∀ x y, R.w x y ≤ a) (price : (m:ℝ)*a ≤ H) :
    Ensures p η (fun _ => Fintype.card C * rowBill m d Λ)
      (fun s => ∀ c x, |(tests c).err p (R.w x) s| < u) := by
  have h (c : C) := local_rows tol hp reg w bound (l c)
    (fun x i => ((l c).load bound an cap x i).trans price)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mem_univ,forall_const] using
    Ensures.all univ (fun _ _ => rowBill m d Λ)
      (fun c s => ∀ x, |(tests c).err p (R.w x) s| < u) h

end VT73.Ten.Layers
end

end

section

/-! # Sampling by independent random permutations

Fixing one output leaves all remaining outputs exchangeable. The identities
below are obtained by summing the probabilities of singleton outputs.
-/
noncomputable section
open Finset
open scoped Classical
namespace VT73.Ten.Layers.Shuffle
open VT73.Sample VT73.Simplified
variable {I : Type} {X : I → Type} {i j : I}

abbrev Draw (X : I → Type) := ∀ i, Equiv.Perm (X i)
def law (X : I → Type) [∀ i, Fintype (X i)] (i : I) (_ : Equiv.Perm (X i)) : ℝ :=
  1 / (Fintype.card (Equiv.Perm (X i)) : ℝ)

lemma valid (X : I → Type) [∀ i, Fintype (X i)] (i : I) :
    law X i ∈ laws (Equiv.Perm (X i)) := by
  refine ⟨fun _ => by unfold law; positivity,?_⟩
  simp [law, Fintype.card_ne_zero]

variable [Fintype I] [∀ i, Fintype (X i)]

def avg (f : Draw X → ℝ) := E (law X) f

lemma const (a : ℝ) : avg (fun _ : Draw X => a) = a := E_const (valid X) a
lemma sum {Y : Type} (S : Finset Y) (z : Draw X → Y → ℝ) :
    avg (fun t => ∑ a ∈ S, z t a) = ∑ a ∈ S, avg (fun t => z t a) := E_sum _ S z
lemma scale (a : ℝ) (g : Draw X → ℝ) :
    avg (fun t => a*g t) = a*avg g := E_mul _ a g

lemma uniform (e : Equiv.Perm (Draw X)) (f : Draw X → ℝ) :
    avg (fun t => f (e t)) = avg f := by
  let k : ℝ := ∏ i, 1/(Fintype.card (Equiv.Perm (X i)) : ℝ)
  exact Equiv.sum_comp e (fun t => k * f t)

def fraction {Y : Type} [Fintype Y] (A : Finset Y) := (A.card:ℝ)/Fintype.card Y

lemma sel_sum {Y : Type} [Fintype Y] (A : Finset Y) (e : Equiv.Perm Y) :
    ∑ x, sel A (e x) = (A.card:ℝ) := by
  rw [Equiv.sum_comp e (sel A)]
  simpa using sum_sel A (fun _ => 1)

/-- Permute the labels of one coordinate, keeping the sampled positions fixed. -/
private def relabel (i : I) (b c : X i) : Equiv.Perm (Draw X) :=
  let p := Function.update (fun k => Equiv.refl (X k)) i (Equiv.swap b c)
  { toFun t k := (t k).trans (p k)
    invFun t k := (t k).trans (p k).symm
    left_inv t := by funext k; ext a; simp
    right_inv t := by funext k; ext a; simp }

private lemma apply_label (i : I) (b c a : X i) (t : Draw X) :
    relabel i b c t i a = Equiv.swap b c (t i a) := by
  simp [relabel]

private lemma fixed_label (hne : i ≠ j) (b c : X i) (t : Draw X) (v : X j) :
    relabel i b c t j v = t j v := by
  simp [relabel,hne.symm]

private lemma singleton_total {Y : Type} (A : Finset Y) (b : Y) :
    (∑ c ∈ A, sel {c} b) = sel A b := by
  simp [sel,eq_comm]

/-- Sum over possible labels in D. In an application D is either the
whole coordinate or the complement of a single known output. -/
private theorem output_rule (a : X i) (A D : Finset (X i)) (sub : A ⊆ D)
    (g : Draw X → ℝ)
    (perm : ∀ b ∈ D, ∀ c ∈ D, ∀ t, g (relabel i b c t) = g t)
    (full : ∀ t : Draw X, t i a ∉ D → g t = 0) :
    (D.card:ℝ) * avg (fun t : Draw X => sel A (t i a) * g t) = (A.card:ℝ) * avg g := by
  let q (b : X i) := avg (fun t : Draw X => sel {b} (t i a) * g t)
  have eq (b) (hb : b ∈ D) (c) (hc : c ∈ D) : q b = q c := by
    unfold q
    rw [← uniform (relabel i b c)]
    apply congrArg (avg (X := X))
    funext t
    rw [apply_label,perm b hb c hc]
    have move : Equiv.swap b c (t i a) = b ↔ t i a = c := by
      rw [Equiv.apply_eq_iff_eq_symm_apply]
      simp
    simp only [sel,mem_singleton,move]
  have eval (B : Finset (X i)) : avg (fun t : Draw X => sel B (t i a) * g t) = ∑ b ∈ B, q b := by
    unfold q
    rw [← sum B (fun t b => sel {b} (t i a) * g t)]
    simp_rw [← sum_mul,singleton_total]
  have total : (∑ b ∈ D, q b) = avg g := by
    rw [← eval]
    congr 1
    funext t
    by_cases h : t i a ∈ D
    · simp [sel,h]
    simp [full t h]
  rw [eval,← total, mul_sum]
  calc
    _ = ∑ c ∈ A, ∑ b ∈ D, q b := by
      apply sum_congr rfl
      intro c hc
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun b hb => eq c (sub hc) b hb
    _ = _ := by simp

lemma marginal (a : X i) (A : Finset (X i)) :
    avg (fun t : Draw X => sel A (t i a)) = fraction A := by
  have h := output_rule a A univ (subset_univ _) (fun _ => 1) (by simp) (by simp)
  simp only [card_univ,mul_one,const] at h
  rw [fraction, eq_div_iff (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩).ne' :
    (Fintype.card (X i):ℝ) ≠ 0),mul_comm]
  exact h

lemma independent (ne : i ≠ j) (a : X i) (v : X j)
    (A : Finset (X i)) (C : Finset (X j)) :
    avg (fun t : Draw X => sel A (t i a) * sel C (t j v)) =
      fraction A * fraction C := by
  have hn : (Fintype.card (X i):ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  have h := output_rule a A univ (subset_univ _) (fun t => sel C (t j v))
    (by intro b _ c _ t; rw [fixed_label ne]) (by simp)
  rw [card_univ] at h
  rw [← marginal (X := X) v C, fraction, div_mul_eq_mul_div, eq_div_iff hn,mul_comm]
  exact h

lemma without_replacement {a u : X i} {A B : Finset (X i)}
    (ne : a ≠ u) (dis : Disjoint A B) :
    ((Fintype.card (X i):ℝ)-1) *
      avg (fun t : Draw X => sel A (t i a) * sel B (t i u)) =
        A.card * fraction B := by
  let F (t : Draw X) (b : X i) := sel {b} (t i u)
  have per (v) (hv : v ∈ B) :
      ((Fintype.card (X i):ℝ)-1) * avg (fun t => sel A (t i a) * F t v) =
       (A.card:ℝ) * avg (fun t => F t v) := by
    let D := (univ : Finset (X i)).erase v
    have sub : A ⊆ D := by
      intro w hw
      exact mem_erase.mpr ⟨fun e => disjoint_left.mp dis hw (e.symm ▸ hv),mem_univ _⟩
    have sz : (D.card:ℝ) = Fintype.card (X i) - (1:ℝ) := by
      have plus := card_erase_add_one (mem_univ v)
      rw [eq_sub_iff_add_eq]
      exact_mod_cast plus.trans card_univ
    rw [← sz]
    refine output_rule a A D sub _ ?_ ?_
    · intro b hb c hc t
      have eq : Equiv.swap b c (t i u) = v ↔ t i u = v := by
        have fix : Equiv.swap b c v = v :=
          Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hb).1.symm (mem_erase.mp hc).1.symm
        exact (congrArg (fun z => Equiv.swap b c (t i u) = z) fix).symm.to_iff.trans (Equiv.swap b c).injective.eq_iff
      simp only [F,apply_label,sel,mem_singleton,eq]
    · intro t h
      have tv : t i a = v := by simpa [D] using h
      have hn : t i u ≠ v := by rw [← tv]; exact (t i).injective.ne ne.symm
      simp [F,sel,hn]
  have split (t : Draw X) : sel B (t i u) = ∑ b ∈ B, F t b := (singleton_total B _).symm
  rw [← marginal (X := X) u B]
  simp_rw [split,mul_sum]
  rw [sum B (fun t b => sel A (t i a) * F t b),sum B F, mul_sum,mul_sum]
  exact sum_congr rfl per

end VT73.Ten.Layers.Shuffle

end
end
