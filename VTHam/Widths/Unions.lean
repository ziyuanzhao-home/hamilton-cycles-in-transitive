import VTHam.Widths.Blocks

/-!
Balanced unions used for ordinary-to-switch references, each of the fifteen
cores and the whole reserve. No additional classes are allocated.
-/

namespace VTHam.Widths
noncomputable section

open scoped Classical Function

variable {ℓ : ℕ}

lemma card_of_parts {I : Type} [Fintype I] (f : I → Finset (Slot ℓ))
    (dis : Pairwise (Disjoint on f)) {m : ℕ} (size : ∀ i, (f i).card = m) :
    (Finset.univ.biUnion f).card = Fintype.card I * m := by
  rw [Finset.card_biUnion (fun i _ j _ hij => dis hij)]
  simp only [size, Finset.sum_const, Finset.card_univ, smul_eq_mul]

def allA (ℓ : ℕ) : Finset (Slot ℓ) :=
  Finset.univ.biUnion (fun i : Fin ℓ => ordinary (.inl i))

def switches (ℓ : ℕ) : Finset (Slot ℓ) := Finset.univ.biUnion (switchLayer ℓ)

def core (ℓ : ℕ) (a : Fin 15) : Finset (Slot ℓ) := Finset.univ.biUnion (treeLayer ℓ a)

def reserve (ℓ : ℕ) : Finset (Slot ℓ) :=
  switches ℓ ∪ Finset.univ.biUnion (core ℓ)

lemma mem_allA {x : Slot ℓ} :
    x ∈ allA ℓ ↔ ∃ i : Fin ℓ, owner x = .ordinary (.inl i) := by
  simp only [allA, Finset.mem_biUnion, Finset.mem_univ, true_and, ordinary, Block.mem_cells]

lemma mem_switches {x : Slot ℓ} :
    x ∈ switches ℓ ↔ ∃ i, owner x = .switches i := by
  simp only [switches, Finset.mem_biUnion, Finset.mem_univ, true_and, switchLayer,
    Block.mem_cells]

lemma mem_core {x : Slot ℓ} {a : Fin 15} :
    x ∈ core ℓ a ↔ ∃ i, owner x = .tree a i := by
  simp only [core, Finset.mem_biUnion, Finset.mem_univ, true_and, treeLayer, Block.mem_cells]

lemma mem_reserve {x : Slot ℓ} :
    x ∈ reserve ℓ ↔ (∃ i, owner x = .switches i) ∨ (∃ a i, owner x = .tree a i) := by
  simp only [reserve, Finset.mem_union, mem_switches, Finset.mem_biUnion, Finset.mem_univ,
    true_and, mem_core]

lemma disjoint_cores {a b : Fin 15} (hab : a ≠ b) :
    Disjoint (core ℓ a) (core ℓ b) := by
  apply Finset.disjoint_left.mpr
  intro x ha hb
  obtain ⟨i, hi⟩ := mem_core.mp ha
  obtain ⟨j, hj⟩ := mem_core.mp hb
  exact hab (Block.tree.inj (hi.symm.trans hj)).1

lemma disjoint_switches_core (ℓ : ℕ) (a : Fin 15) :
    Disjoint (switches ℓ) (core ℓ a) := by
  apply Finset.disjoint_left.mpr
  intro x hs ha
  obtain ⟨i, hi⟩ := mem_switches.mp hs
  obtain ⟨j, hj⟩ := mem_core.mp ha
  cases hi.symm.trans hj

lemma reserve_ordinary (i : Row ℓ) : Disjoint (reserve ℓ) (ordinary i) := by
  apply Finset.disjoint_left.mpr
  intro x hr ho
  have he : owner x = Block.ordinary i := Block.mem_cells.mp ho
  rcases mem_reserve.mp hr with (⟨j,hj⟩ | ⟨a,j,hj⟩) <;> cases he.symm.trans hj

lemma reserve_column (s : Bool) (j : Fin (steps ℓ + 1)) :
    Disjoint (reserve ℓ) (column s j) := by
  apply Finset.disjoint_left.mpr
  intro x hr ho
  have he : owner x = Block.column s j := Block.mem_cells.mp ho
  rcases mem_reserve.mp hr with (⟨i,hi⟩ | ⟨a,i,hi⟩) <;> cases he.symm.trans hi

lemma disjoint_switch_allA (ℓ : ℕ) (t : Fin 2) :
    Disjoint (switchLayer ℓ t) (allA ℓ) := by
  apply Finset.disjoint_left.mpr
  intro x hs ha
  have he : owner x = Block.switches t := Block.mem_cells.mp hs
  obtain ⟨i,hi⟩ := mem_allA.mp ha
  cases he.symm.trans hi

lemma card_allA (ℓ : ℕ) : (allA ℓ).card = h * ℓ := by
  have dis : Pairwise (Disjoint on (fun i : Fin ℓ => ordinary (.inl i))) := by
    intro i j hij
    exact Block.disjoint (fun he => hij (Sum.inl.inj (Block.ordinary.inj he)))
  rw [allA, card_of_parts _ dis (fun _ => card_ordinary _), Fintype.card_fin, mul_comm]

lemma card_switches (ℓ : ℕ) : (switches ℓ).card = 2 * (h * ℓ) := by
  have dis : Pairwise (Disjoint on switchLayer ℓ) := by
    intro i j hij
    exact Block.disjoint (fun he => hij (Block.switches.inj he))
  rw [switches, card_of_parts _ dis (card_switchLayer ℓ), Fintype.card_fin]

lemma card_core (ℓ : ℕ) (a : Fin 15) : (core ℓ a).card = 128 * (h * ℓ) := by
  have dis : Pairwise (Disjoint on treeLayer ℓ a) := by
    intro i j hij
    exact Block.disjoint (fun he => hij (Block.tree.inj he).2)
  rw [core, card_of_parts _ dis (card_treeLayer ℓ a), Fintype.card_fin]
  ring

lemma card_all_reserve (ℓ : ℕ) : (reserve ℓ).card = 1922 * (h * ℓ) := by
  have dis : Disjoint (switches ℓ) (Finset.univ.biUnion (core ℓ)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (disjoint_switches_core ℓ a) hx ha
  rw [reserve, Finset.card_union_of_disjoint dis, card_switches,
    card_of_parts _ (fun _ _ hne => disjoint_cores hne) (card_core ℓ), Fintype.card_fin]
  ring

lemma width_reserve (ℓ b : ℕ) : width b (reserve ℓ) = rho ℓ b := by
  rw [width, card_all_reserve, rho, z]
  push_cast
  ring

lemma switch_width (ℓ b : ℕ) (i : Fin 2) :
    width b (switchLayer ℓ i) = z ℓ b := by
  rw [width, card_switchLayer, Nat.cast_mul, z]

lemma tree_width (ℓ b : ℕ) (a : Fin 15) (i : Fin 64) :
    width b (treeLayer ℓ a i) = 2 * z ℓ b := by
  rw [width, card_treeLayer, z]
  push_cast
  ring

lemma core_width (ℓ b : ℕ) (a : Fin 15) :
    width b (core ℓ a) = 128 * z ℓ b := by
  rw [width, card_core, z]
  push_cast
  ring

lemma column_width (b : ℕ) (s : Bool) (j : Fin (steps ℓ + 1)) :
    width b (column s j) = receiving ℓ b s := by
  rw [width, card_column, receiving]

lemma match_width (b : ℕ) {U V : Finset (Slot ℓ)} (he : U.card = V.card) :
    width b U = width b V := by rw [width, width, he]

lemma attachment_width (b : ℕ) (s : Bool) (i : Fin (rows ℓ s)) :
    width b (ordinary (row s i)) = 60 * width b (last s i) := by
  rw [width, card_ordinary, width, card_last, h]
  norm_num

lemma extension_width (b : ℕ) (i : Fin (ℓ ^ 2)) :
    width b (gate i) = 60 * width b (ordinary (.inr i)) := by
  rw [width, card_gate, width, card_ordinary, h]
  push_cast
  ring

end

end VTHam.Widths
