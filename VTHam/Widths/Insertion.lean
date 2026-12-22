import VTHam.Widths.Placement
import VTHam.Widths.Costs

/-!
Insertion requests are determined by the table before any cycle is
packed. A request for the outside slots may contain unused classes,
since the enlargement lemma is applied only to the required copies.
-/

namespace VTHam.Widths
noncomputable section

open scoped Classical

variable {ℓ b : ℕ} {β : ℝ}

def rowAt (s : Bool) (i : Fin (ℓ ^ 2)) : Finset (Slot ℓ) :=
  if hi : i.val < rows ℓ s then ordinary (row s ⟨i.val,hi⟩) else ∅

def exterior (s : Bool) (i : Fin (ℓ ^ 2)) : Finset (Slot ℓ) :=
  gate i ∪ rowAt s i

lemma mem_exterior {s : Bool} {i : Fin (ℓ ^ 2)} {x : Slot ℓ} :
    x ∈ exterior s i ↔ owner x = .gate i ∨
      ∃ j : Fin (rows ℓ s), j.val = i.val ∧ owner x = .ordinary (row s j) := by
  rw [exterior, Finset.mem_union, gate, Block.mem_cells, rowAt]
  apply or_congr_right
  constructor
  · split
    · intro hx
      exact ⟨_, rfl, Block.mem_cells.mp hx⟩
    · simp
  · rintro ⟨j,hj,he⟩
    have hi : i.val < rows ℓ s := hj ▸ j.isLt
    rw [dite_eq_left hi, ordinary, Block.mem_cells]
    exact he.trans (congrArg (fun z => Block.ordinary (row s z)) (Fin.ext hj))

lemma exterior_disjoint (s : Bool) {i j : Fin (ℓ ^ 2)} (hne : i ≠ j) :
    Disjoint (exterior s i) (exterior s j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  rcases mem_exterior.mp hi with hi | ⟨r,hr,hi⟩ <;>
    rcases mem_exterior.mp hj with hj | ⟨r',hr',hj⟩
  · exact hne (Block.gate.inj (hi.symm.trans hj))
  · cases hi.symm.trans hj
  · cases hi.symm.trans hj
  · have he := row_inj s (Block.ordinary.inj (hi.symm.trans hj))
    exact hne (Fin.ext (hr.symm.trans ((congrArg Fin.val he).trans hr')))

lemma exterior_column (s t : Bool) (i : Fin (ℓ ^ 2)) (j : Fin (steps ℓ + 1)) :
    Disjoint (exterior s i) (column t j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  have he : owner x = .column t j := Block.mem_cells.mp hj
  rcases mem_exterior.mp hi with hi | ⟨r,hr,hi⟩ <;> cases he.symm.trans hi

lemma exterior_apart (hℓ : 0 < ℓ) (s : Bool) (i : Fin (ℓ ^ 2)) (k : Step ℓ)
    (t : Bool) : Disjoint (exterior s i) ((step hℓ s k).slots t) := by
  rw [step, Request.slots_opposite]
  split <;> exact exterior_column _ _ _ _

lemma exterior_card (s : Bool) (i : Fin (ℓ ^ 2)) :
    h ^ 2 ≤ (exterior s i).card ∧ (exterior s i).card ≤ h ^ 2 + h := by
  have small : (rowAt s i).card ≤ h := by
    unfold rowAt
    split
    · exact (card_ordinary _).le
    · simp
  rw [exterior]
  constructor
  · exact (card_gate i).symm.le.trans (Finset.card_le_card Finset.subset_union_left)
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_gate i).le small)

lemma exterior_small (hℓ : 0 < ℓ) (hb : 0 < b) (s : Bool) (i : Fin (ℓ ^ 2)) :
    width b (exterior s i) ≤ 2 * gateWidth ℓ b := by
  rw [width, gateWidth, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (unitWidth_pos hℓ hb).le
  exact_mod_cast (exterior_card s i).2.trans (by decide : h ^ 2 + h ≤ 2 * h ^ 2)

def insertAt (r : Sized β ℓ) (s : Bool) (i : Fin (ℓ ^ 2)) (o : Bool) : Cross ℓ := by
  have hpos : 0 < (exterior s i).card := lt_of_lt_of_le (by decide) (exterior_card s i).1
  refine ⟨(Request.diag hpos,step r.pos s (insertion r.pos i,o)),?_,?_⟩
  · intro t
    cases t <;> exact exterior_apart r.pos s i (insertion r.pos i,o) _
  · have he := (step r.pos s (insertion r.pos i,o)).card_slots false
    rw [← he, step, Request.slots_opposite]
    have bound := (exterior_card s i).2.trans ((show h ^ 2 + h ≤ 1000000 by decide).trans
      (r.length.trans (rows_bounds r.pos s).1))
    change (exterior s i).card ≤ _
    split <;> rw [card_column] <;> exact bound

def returnAt (r : Sized β ℓ) : Cross ℓ := by
  have hpos : 0 < (reserve ℓ).card := by
    rw [card_all_reserve]
    have := r.pos
    unfold h
    positivity
  have hc : 0 < (column (ℓ := ℓ) true 0).card := by
    rw [card_column]
    exact lt_of_lt_of_le r.pos (rows_bounds r.pos true).1
  refine ⟨(Request.diag hpos, Request.diag hc), ?_, ?_⟩
  · intro t
    cases t <;> exact reserve_column _ _
  · change (reserve ℓ).card ≤ (column true (0 : Fin (steps ℓ + 1))).card
    rw [card_all_reserve, card_column]
    change 1922 * (h * ℓ) ≤ ℓ ^ 2
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right _ ((by decide : 1922 * h ≤ 1000000).trans r.length)

lemma insert_budget (r : Sized β ℓ) (hb : 0 < b) (s : Bool) (i : Fin (ℓ ^ 2)) (o : Bool)
    {m : InsertionIndex → ℕ} {q : InsertionIndex → ℝ}
    (mul : ∀ j, m j ≤ 11) (cap : ∀ j, q j ≤ gateWidth ℓ b) :
    (insertAt r s i o).val.1.mass b + cost m q ≤ β * (insertAt r s i o).val.2.mass b := by
  change width b (exterior s i) + cost m q ≤ β * (step r.pos s (insertion r.pos i,o)).mass b
  rw [step_mass]
  exact r.insertion_budget hb s (exterior_small r.pos hb s i) mul cap

lemma return_budget (r : Sized β ℓ) (hb : 0 < b) {m : ReturnIndex ℓ → ℕ}
    {q : ReturnIndex ℓ → ℝ} (mul : ∀ j, m j ≤ 4)
    (cap : ∀ j, q j ≤ (returnRequest r.pos j).mass b) :
    (returnAt r).val.1.mass b + cost m q ≤ β * (returnAt r).val.2.mass b := by
  change width b (reserve ℓ) + cost m q ≤ β * width b (column (ℓ := ℓ) true 0)
  rw [column_width]
  exact r.return_budget hb mul cap

end

end VTHam.Widths
