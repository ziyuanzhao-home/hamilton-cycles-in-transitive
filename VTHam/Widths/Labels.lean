import VTHam.Widths.Requests
import Mathlib.Data.Finset.Prod

/-!
A permutation alphabet for the table. The first coordinate separates
the two shores when a single shuffle is used on the double cover.
In the original bipartition it is the unique element of Fin 1.
-/

namespace VTHam.Widths
noncomputable section
open scoped Classical

variable {ℓ b k : ℕ}

abbrev Label (ℓ b k : ℕ) := Fin b × Slot ℓ × Fin k

def target (k : ℕ) (r : Request ℓ) (t : Bool) (p : Fin b) :
    Finset (Label ℓ b k) := {p} ×ˢ (r.slots t ×ˢ Finset.univ)

def cell (k : ℕ) (p : Fin b) (x : Slot ℓ) : Finset (Label ℓ b k) :=
  {p} ×ˢ ({x} ×ˢ Finset.univ)

lemma card_label (ℓ b k : ℕ) :
    Fintype.card (Label ℓ b k) = k * denom ℓ b := by
  simp only [Label, Fintype.card_prod, Fintype.card_fin, denom]
  ring

lemma card_cell (p : Fin b) (x : Slot ℓ) :
    (cell k p x).card = k := by
  simp only [cell, Finset.card_product, Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin, one_mul]

lemma mem_cell {p : Fin b} {x : Slot ℓ} {l : Label ℓ b k} :
    l ∈ cell k p x ↔ l.1 = p ∧ l.2.1 = x := by
  simp only [cell, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]

lemma mem_target {r : Request ℓ} {t : Bool} {p : Fin b} {l : Label ℓ b k} :
    l ∈ target k r t p ↔ l.1 = p ∧ l.2.1 ∈ r.slots t := by
  simp only [target, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]

lemma target_eq (r : Request ℓ) (t : Bool) (p : Fin b) :
    target k r t p = (r.slots t).biUnion (cell k p) := by
  ext l
  rw [mem_target, Finset.mem_biUnion]
  constructor
  · rintro ⟨hp,hx⟩
    exact ⟨_, hx, mem_cell.mpr ⟨hp,rfl⟩⟩
  · rintro ⟨x,hx,hl⟩
    exact ⟨(mem_cell.mp hl).1, (mem_cell.mp hl).2.symm ▸ hx⟩

lemma card_target (r : Request ℓ) (t : Bool) (p : Fin b) :
    (target k r t p).card = r.val.1.card * k := by
  simp only [target, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_univ, Fintype.card_fin, Request.card_slots]

lemma target_exact (hℓ : 0 < ℓ) (hb : 0 < b) (r : Request ℓ) (t : Bool) (p : Fin b) :
    ((target k r t p).card : ℝ) = r.mass b * (Fintype.card (Label ℓ b k) : ℝ) := by
  rw [card_target, Nat.cast_mul, card_label, Request.mass, width, mul_assoc,
    ← (quota hℓ hb k).2.1]

lemma target_separated {p q : Fin b} (he : p ≠ q) (r r' : Request ℓ) (t u : Bool) :
    Disjoint (target k r t p) (target k r' u q) := by
  apply Finset.disjoint_left.mpr
  intro l hl hl'
  exact he ((mem_target.mp hl).1.symm.trans (mem_target.mp hl').1)

lemma target_disjoint {r r' : Request ℓ} (hsep : r.Apart r') (t : Bool) (p : Fin b) :
    Disjoint (target k r t p) (target k r' t p) := by
  apply Finset.disjoint_left.mpr
  intro l hl hl'
  exact Finset.disjoint_left.mp (hsep t) (mem_target.mp hl).2 (mem_target.mp hl').2

def dual (t : Bool) : Fin 2 := if t then 1 else 0

lemma dual_inj : Function.Injective dual := by
  rintro (_|_) (_|_) he <;> first | rfl | cases he

lemma label_large (hℓ : 0 < ℓ) (hb : 0 < b) (hk : 1025 ≤ k) :
    (1025 : ℝ) ≤ Fintype.card (Label ℓ b k) := by
  rw [card_label]
  exact_mod_cast hk.trans (Nat.le_mul_of_pos_right k (denom_pos hℓ hb))

end

end VTHam.Widths
