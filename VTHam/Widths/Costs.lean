import VTHam.Widths.Requests
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Each term counts a particular support, including the two opposite-side
requests for every inter-layer matching. This avoids a factor equal to
the number of ordinary layers when paying for the cut edges.
-/

namespace VTHam.Widths
noncomputable section
open scoped Classical

variable {ℓ b : ℕ}

/-- The common switch layer precedes layer zero. -/
def acrossTree (hℓ : 0 < ℓ) (a : Fin 15) : Option (Fin 63) → Bool → Request ℓ
  | none => startTree hℓ a
  | some i => nextTree hℓ a i

lemma across_mass (hℓ : 0 < ℓ) (a : Fin 15) (i : Option (Fin 63)) (o : Bool) :
    (acrossTree hℓ a i o).mass b = 2 * z ℓ b := by
  cases i
  · exact start_mass hℓ _ _
  · exact next_mass hℓ _ _ _

/-- In order: within each switch layer (one reference support and one
packing graph), reference in every individual tree layer, support on
each core, opposite pairs of consecutive layers starting at Z,
opposite pairs between allA and each switch layer, packing graphs on A. -/
abbrev ReturnIndex (ℓ : ℕ) :=
  (Fin 2 × Bool) ⊕ (Fin 15 × Fin 64) ⊕ Fin 15 ⊕
    (Fin 15 × Option (Fin 63) × Bool) ⊕ (Fin 2 × Bool) ⊕ Fin ℓ

def returnRequest (hℓ : 0 < ℓ) : ReturnIndex ℓ → Request ℓ
  | .inl x => Request.diag (U := switchLayer ℓ x.1)
      (by rw [card_switchLayer]; unfold h; positivity)
  | .inr (.inl x) => Request.diag (U := treeLayer ℓ x.1 x.2)
      (by rw [card_treeLayer]; unfold h; positivity)
  | .inr (.inr (.inl a)) => Request.diag (U := core ℓ a)
      (by rw [card_core]; unfold h; positivity)
  | .inr (.inr (.inr (.inl x))) => acrossTree hℓ x.1 x.2.1 x.2.2
  | .inr (.inr (.inr (.inr (.inl x)))) => toSwitch hℓ x.1 x.2
  | .inr (.inr (.inr (.inr (.inr i)))) => Request.diag (U := ordinary (.inl i))
      (by rw [card_ordinary]; decide)

lemma diag_mass {S : Finset (Slot ℓ)} (hs : 0 < S.card) :
    (Request.diag hs).mass b = width b S := rfl

lemma ordinary_mass (i : Row ℓ) : width b (ordinary i) = (h : ℝ) * unitWidth ℓ b := by
  rw [width, card_ordinary]

lemma return_total (hℓ : 0 < ℓ) (b : ℕ) :
    (∑ j, (returnRequest hℓ j).mass b) = 7689 * z ℓ b := by
  simp only [Fintype.sum_sum_type, returnRequest, diag_mass, switch_width, tree_width,
    core_width, across_mass, switch_mass, ordinary_mass, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option]
  unfold z
  push_cast
  ring

def cost {K : Type} [Fintype K] (m : K → ℕ) (q : K → ℝ) : ℝ := ∑ j, (m j : ℝ) * q j

lemma cost_bound {K : Type} [Fintype K] {q w : K → ℝ} {m : K → ℕ} {M : ℕ}
    (mul : ∀ j, m j ≤ M) (cap : ∀ j, q j ≤ w j) (pos : ∀ j, 0 ≤ w j) :
    cost m q ≤ (M : ℝ) * ∑ j, w j := by
  rw [cost, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (cap j) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast mul j) (pos j))

lemma rho_pos (hℓ : 0 < ℓ) (hb : 0 < b) : 0 < rho ℓ b := by
  have := unitWidth_pos hℓ hb
  unfold rho z h
  positivity

lemma return_cost (hℓ : 0 < ℓ) (hb : 0 < b) {m : ReturnIndex ℓ → ℕ}
    {q : ReturnIndex ℓ → ℝ} (mul : ∀ j, m j ≤ 4)
    (cap : ∀ j, q j ≤ (returnRequest hℓ j).mass b) :
    rho ℓ b + cost m q ≤ 21 * rho ℓ b := by
  have bound := cost_bound mul cap (fun j => ((returnRequest hℓ j).pos hℓ hb).le)
  rw [return_total] at bound
  have hp := rho_pos hℓ hb
  unfold rho at hp ⊢
  norm_num at bound
  linarith only [bound,hp]

/-- The three reference matchings, the two packing supports and the
two supports for attachments and extensions. A missing layer or edge
family may be charged with multiplicity zero. -/
abbrev InsertionIndex := Fin 7

def gateWidth (ℓ b : ℕ) : ℝ := (h : ℝ) ^ 2 * unitWidth ℓ b

lemma insertion_cost (hℓ : 0 < ℓ) (hb : 0 < b)
    {m : InsertionIndex → ℕ} {q : InsertionIndex → ℝ} {outside : ℝ}
    (small : outside ≤ 2 * gateWidth ℓ b)
    (mul : ∀ j, m j ≤ 11) (cap : ∀ j, q j ≤ gateWidth ℓ b) :
    outside + cost m q ≤ 79 * gateWidth ℓ b := by
  have hw : 0 ≤ gateWidth ℓ b :=
    mul_nonneg (sq_nonneg _) (unitWidth_pos hℓ hb).le
  have bound := cost_bound mul (w := fun _ => gateWidth ℓ b) cap (fun _ => hw)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at bound
  norm_num at bound
  linarith only [bound,small]

/-- A single choice of ℓ is sufficient for all uses of the enlargement
lemma, on both the bipartite graph and the double cover. -/
structure Sized (β : ℝ) (ℓ : ℕ) : Prop where
  even : Even ℓ
  length : 1000000 ≤ ℓ
  scale : 3000000 ≤ β * ℓ

namespace Sized

variable {β : ℝ} (r : Sized β ℓ)

include r

lemma pos : 0 < ℓ := lt_of_lt_of_le (by decide) r.length

lemma scalar : 0 < β := by
  by_contra! hn
  have hn' := mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg ℓ)
  linarith only [r.scale,hn']

lemma sufficient (hb : 0 < b) :
    rho ℓ b ≤ receiving ℓ b true ∧
    21 * rho ℓ b ≤ β * receiving ℓ b true := by
  have hu := unitWidth_pos r.pos hb
  have hmul : 0 ≤ (ℓ : ℝ) * unitWidth ℓ b := by positivity
  have ln : (1000000 : ℝ) ≤ ℓ := by exact_mod_cast r.length
  unfold rho z h receiving
  simp only [rows,Nat.cast_pow]
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ln hmul,hmul]
  · linarith only [mul_le_mul_of_nonneg_right r.scale hmul,hmul]

lemma sufficient_step (hb : 0 < b) (s : Bool) :
    2 * gateWidth ℓ b ≤ receiving ℓ b s ∧
    79 * gateWidth ℓ b ≤ β * receiving ℓ b s := by
  have hu := unitWidth_pos r.pos hb
  have ht : (ℓ : ℝ) ≤ rows ℓ s := by exact_mod_cast (rows_bounds r.pos s).1
  have ln : (1000000 : ℝ) ≤ ℓ := by exact_mod_cast r.length
  have hv := r.scale.trans (mul_le_mul_of_nonneg_left ht r.scalar.le)
  unfold gateWidth h receiving
  push_cast
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [ln,ht]) hu.le
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hv]) hu.le

lemma return_budget (hb : 0 < b) {m : ReturnIndex ℓ → ℕ} {q : ReturnIndex ℓ → ℝ}
    (mul : ∀ j, m j ≤ 4) (cap : ∀ j, q j ≤ (returnRequest r.pos j).mass b) :
    width b (reserve ℓ) + cost m q ≤ β * receiving ℓ b true := by
  rw [width_reserve]
  exact (return_cost r.pos hb mul cap).trans (r.sufficient hb).2

lemma insertion_budget (hb : 0 < b) (s : Bool) {m : InsertionIndex → ℕ}
    {q : InsertionIndex → ℝ} {outside : ℝ} (small : outside ≤ 2 * gateWidth ℓ b)
    (mul : ∀ j, m j ≤ 11) (cap : ∀ j, q j ≤ gateWidth ℓ b) :
    outside + cost m q ≤ β * receiving ℓ b s :=
  (insertion_cost r.pos hb small mul cap).trans (r.sufficient_step hb s).2

end Sized

end

end VTHam.Widths
