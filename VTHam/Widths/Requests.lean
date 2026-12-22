import VTHam.Widths.Unions

/-!
A universal finite request family. Its members specify the classes to
take on each side, including opposite sides of two different blocks.
Only nonempty sets of equal size are admitted. Supporting graphs
between layers use the disjoint, ordered subfamily of pairs.
-/

namespace VTHam.Widths
noncomputable section

open scoped Classical

abbrev Request (ℓ : ℕ) := {p : Finset (Slot ℓ) × Finset (Slot ℓ) //
    0 < p.1.card ∧ p.1.card = p.2.card}

variable {ℓ b : ℕ}

namespace Request

def slots (r : Request ℓ) (t : Bool) := if t then r.val.2 else r.val.1

def mass (r : Request ℓ) (b : ℕ) : ℝ := width b r.val.1

def Apart (r r' : Request ℓ) := ∀ t, Disjoint (r.slots t) (r'.slots t)

def make {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card) :
    Request ℓ := ⟨(U,W), hu, eq⟩

def diag {U : Finset (Slot ℓ)} (hu : 0 < U.card) : Request ℓ :=
  make hu rfl

lemma card_slots (r : Request ℓ) (t : Bool) : (r.slots t).card = r.val.1.card := by
  cases t
  · rfl
  · exact r.property.2.symm

lemma nonempty (r : Request ℓ) (t : Bool) : (r.slots t).Nonempty :=
  by rw [← Finset.card_pos, card_slots]; exact r.property.1

lemma mass_slots (r : Request ℓ) (b : ℕ) (t : Bool) : width b (r.slots t) = r.mass b :=
  match_width b (card_slots r t)

lemma pos (r : Request ℓ) (hℓ : 0 < ℓ) (hb : 0 < b) : 0 < r.mass b :=
  width_pos hℓ hb (Finset.card_pos.mp r.property.1)

lemma cap (r : Request ℓ) (hℓ : 0 < ℓ) (hb : 0 < b) : r.mass b ≤ 1 :=
  width_le hℓ hb _

/-- With orientation false put U on the false side and W on the true side.
Orientation true gives the second reference request. -/
def opposite {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card)
    (o : Bool) : Request ℓ :=
  if o then make (show 0 < W.card by rw [← eq]; exact hu) eq.symm else make hu eq

lemma slots_opposite {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card)
    (o t : Bool) : (opposite hu eq o).slots t = if o = t then U else W := by
  cases o <;> cases t <;> rfl

lemma mass_opposite {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card)
    (o : Bool) : (opposite hu eq o).mass b = width b U := by
  rw [← mass_slots _ _ o, slots_opposite, ite_eq_left rfl]

lemma opposite_apart {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card)
    (hd : Disjoint U W) : (opposite hu eq false).Apart (opposite hu eq true) := by
  rintro (_|_)
  · exact hd
  · exact hd.symm

lemma opposite_cover {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card)
    (t : Bool) :
    (opposite hu eq false).slots t ∪ (opposite hu eq true).slots t = U ∪ W := by
  cases t
  · rfl
  · exact Finset.union_comm _ _

end Request

abbrev Cross (ℓ : ℕ) := {p : Request ℓ × Request ℓ //
    p.1.Apart p.2 ∧ p.1.val.1.card ≤ p.2.val.1.card}

lemma cross_width (r : Cross ℓ) (hℓ : 0 < ℓ) (hb : 0 < b) :
    r.val.1.mass b ≤ r.val.2.mass b :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast r.property.2) (unitWidth_pos hℓ hb).le

def attach (s : Bool) (i : Fin (rows ℓ s)) : Cross ℓ := by
  have py : 0 < (last s i).card := by rw [card_last]; decide
  have po : 0 < (ordinary (row s i)).card := by rw [card_ordinary]; decide
  refine ⟨(Request.diag py, Request.diag po), ?_, ?_⟩
  · intro t
    have hd : Disjoint (column s (Fin.last (steps ℓ))) (ordinary (row s i)) :=
      Block.disjoint (by intro he; cases he)
    cases t <;> exact hd.mono_left (last_subset _ _)
  · change (last s i).card ≤ (ordinary (row s i)).card
    rw [card_last, card_ordinary]
    decide

def extendGate (i : Fin (ℓ ^ 2)) : Cross ℓ := by
  have po : 0 < (ordinary (Sum.inr i)).card := by rw [card_ordinary]; decide
  have pg : 0 < (gate i).card := by rw [card_gate]; decide
  refine ⟨(Request.diag po, Request.diag pg), ?_, ?_⟩
  · intro t
    have hd : Disjoint (ordinary (.inr i)) (gate i) :=
      Block.disjoint (by intro he; cases he)
    cases t <;> exact hd
  · change (ordinary (.inr i)).card ≤ (gate i).card
    rw [card_ordinary, card_gate]
    decide

lemma attach_ratio (s : Bool) (i : Fin (rows ℓ s)) :
    (attach s i).val.2.mass b = 60 * (attach s i).val.1.mass b :=
  attachment_width b s i

lemma gate_ratio (i : Fin (ℓ ^ 2)) :
    (extendGate i).val.2.mass b = 60 * (extendGate i).val.1.mass b :=
  extension_width b i

def toSwitch (hℓ : 0 < ℓ) (t : Fin 2) : Bool → Request ℓ :=
  Request.opposite (U := allA ℓ) (W := switchLayer ℓ t)
    (by rw [card_allA]; unfold h; positivity) (by rw [card_allA, card_switchLayer])

def startTree (hℓ : 0 < ℓ) (a : Fin 15) : Bool → Request ℓ :=
  Request.opposite (U := switches ℓ) (W := treeLayer ℓ a 0)
    (by rw [card_switches]; unfold h; positivity) (by rw [card_switches, card_treeLayer])

def nextTree (hℓ : 0 < ℓ) (a : Fin 15) (i : Fin 63) : Bool → Request ℓ :=
  Request.opposite (U := treeLayer ℓ a i.castSucc) (W := treeLayer ℓ a i.succ)
    (by rw [card_treeLayer]; unfold h; positivity) (by rw [card_treeLayer, card_treeLayer])

lemma switch_mass (hℓ : 0 < ℓ) (t : Fin 2) (o : Bool) :
    (toSwitch hℓ t o).mass b = z ℓ b := by
  rw [toSwitch, Request.mass_opposite, width, card_allA, Nat.cast_mul, z]

lemma start_mass (hℓ : 0 < ℓ) (a : Fin 15) (o : Bool) :
    (startTree hℓ a o).mass b = 2 * z ℓ b := by
  rw [startTree, Request.mass_opposite, width, card_switches, z]
  push_cast
  ring

lemma next_mass (hℓ : 0 < ℓ) (a : Fin 15) (i : Fin 63) (o : Bool) :
    (nextTree hℓ a i o).mass b = 2 * z ℓ b := by
  rw [nextTree, Request.mass_opposite, tree_width]

end

end VTHam.Widths
