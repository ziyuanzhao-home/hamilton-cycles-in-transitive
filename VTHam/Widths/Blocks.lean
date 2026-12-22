import VTHam.Widths.Table

/-!
Every slot belongs to a unique block of the width table.
The unions used as single layers are given as actual finite subsets.
-/

namespace VTHam.Widths

noncomputable section
open scoped Classical

variable {ℓ : ℕ}

inductive Block (ℓ : ℕ)
  | column (s : Bool) (j : Fin (steps ℓ + 1))
  | ordinary (i : Row ℓ)
  | gate (i : Fin (ℓ ^ 2))
  | switches (i : Fin 2)
  | tree (a : Fin 15) (i : Fin 64)

def owner : Slot ℓ → Block ℓ
  | .inl (j, .inl _) => .column false j
  | .inl (j, .inr _) => .column true j
  | .inr (.inl (i, _)) => .ordinary i
  | .inr (.inr (.inl (i, _))) => .gate i
  | .inr (.inr (.inr (.inl _, t, _))) => .switches t
  | .inr (.inr (.inr (.inr (a, i), _))) => .tree a i

namespace Block

def Cell : Block ℓ → Type
  | .column s _ => Fin (rows ℓ s)
  | .ordinary _ => Fin h
  | .gate _ => Fin (h ^ 2)
  | .switches _ => SwitchRow ℓ
  | .tree _ _ => Slice ℓ

instance (a : Block ℓ) : Fintype a.Cell := by
  cases a <;> unfold Cell <;> infer_instance

def slot : (a : Block ℓ) → a.Cell → Slot ℓ
  | .column s j, i => .inl (j, row s i)
  | .ordinary i, t => .inr (.inl (i,t))
  | .gate i, t => .inr (.inr (.inl (i,t)))
  | .switches t, p => .inr (.inr (.inr (.inl (), t, p)))
  | .tree a i, p => .inr (.inr (.inr (.inr (a,i),p)))

lemma slot_inj (a : Block ℓ) : Function.Injective a.slot := by
  cases a <;> intro i j he <;> simp only [slot, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, true_and] at he
  · exact row_inj _ he
  all_goals exact congrArg Prod.snd he

@[simp] lemma owner_slot (a : Block ℓ) (i : a.Cell) : owner (a.slot i) = a := by
  cases a with
  | column s j => cases s <;> rfl
  | _ => rfl

def cells (a : Block ℓ) := Finset.univ.image a.slot

@[simp] lemma card_cells (a : Block ℓ) :
    a.cells.card = Fintype.card a.Cell := by
  rw [cells, Finset.card_image_of_injective _ a.slot_inj, Finset.card_univ]

lemma slot_mem (a : Block ℓ) (i : a.Cell) : a.slot i ∈ a.cells :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma covered (x : Slot ℓ) : x ∈ (owner x).cells := by
  rcases x with (⟨j, i | i⟩ | ⟨i,p⟩ | ⟨i,p⟩ | ⟨u | ⟨a,j⟩, t, p⟩)
  · exact slot_mem (column false j) i
  · exact slot_mem (column true j) i
  · exact slot_mem (ordinary i) p
  · exact slot_mem (gate i) p
  · exact slot_mem (switches t) p
  · exact slot_mem (tree a j) (t,p)

lemma mem_cells {a : Block ℓ} {x : Slot ℓ} :
    x ∈ a.cells ↔ owner x = a := by
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact owner_slot _ _
  · rintro rfl
    exact covered _

lemma disjoint {a b : Block ℓ} (hne : a ≠ b) : Disjoint a.cells b.cells := by
  apply Finset.disjoint_left.mpr
  intro x ha hb
  exact hne ((mem_cells.mp ha).symm.trans (mem_cells.mp hb))

lemma unique (x : Slot ℓ) : ∃! a : Block ℓ, x ∈ a.cells :=
  ⟨owner x, covered x, fun _ hx => (mem_cells.mp hx).symm⟩

end Block

def column (s : Bool) (j : Fin (steps ℓ + 1)) : Finset (Slot ℓ) :=
  (Block.column s j).cells

def ordinary (i : Row ℓ) : Finset (Slot ℓ) :=
  (Block.ordinary i).cells

def gate (i : Fin (ℓ ^ 2)) : Finset (Slot ℓ) :=
  (Block.gate i).cells

def switchLayer (ℓ : ℕ) (i : Fin 2) : Finset (Slot ℓ) :=
  (Block.switches i).cells

def treeLayer (ℓ : ℕ) (a : Fin 15) (i : Fin 64) : Finset (Slot ℓ) :=
  (Block.tree a i).cells

def last (s : Bool) (i : Fin (rows ℓ s)) : Finset (Slot ℓ) :=
  {(Block.column s (Fin.last (steps ℓ))).slot i}

lemma card_column (s : Bool) (j : Fin (steps ℓ + 1)) :
    (column s j).card = rows ℓ s := by
  rw [column, Block.card_cells]
  exact Fintype.card_fin _

lemma card_ordinary (i : Row ℓ) :
    (ordinary i).card = h := by
  rw [ordinary, Block.card_cells]
  exact Fintype.card_fin _

lemma card_gate (i : Fin (ℓ ^ 2)) :
    (gate i).card = h ^ 2 := by
  rw [gate, Block.card_cells]
  exact Fintype.card_fin _

lemma card_switchLayer (ℓ : ℕ) (i : Fin 2) :
    (switchLayer ℓ i).card = h * ℓ := by
  rw [switchLayer, Block.card_cells]
  change Fintype.card (Fin ℓ × Fin h) = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

lemma card_treeLayer (ℓ : ℕ) (a : Fin 15) (i : Fin 64) :
    (treeLayer ℓ a i).card = 2 * (h * ℓ) := by
  rw [treeLayer, Block.card_cells]
  change Fintype.card (Fin 2 × Fin ℓ × Fin h) = _
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

lemma card_last (s : Bool) (i : Fin (rows ℓ s)) :
    (last s i).card = 1 := Finset.card_singleton _

lemma last_subset (s : Bool) (i : Fin (rows ℓ s)) :
    last s i ⊆ column s (Fin.last (steps ℓ)) :=
  Finset.singleton_subset_iff.mpr (Block.slot_mem _ _)

lemma last_disjoint (s : Bool) {i j : Fin (rows ℓ s)} (hne : i ≠ j) :
    Disjoint (last s i) (last s j) := by
  apply Finset.disjoint_singleton_left.mpr
  exact fun he => hne (Block.slot_inj _ (Finset.mem_singleton.mp he))

lemma last_union (ℓ : ℕ) (s : Bool) :
    Finset.univ.biUnion (@last ℓ s) = column s (Fin.last (steps ℓ)) := by
  ext x
  simp only [Finset.mem_biUnion, last, Finset.mem_singleton, column, Block.cells,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i, hi.symm⟩

end

end VTHam.Widths
