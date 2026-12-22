import VTHam.Exits.Blue

/-!
Open each root edge in the temporary blue graph and give its
non-root end one incidence of the corresponding virtual pair.
The degree identity is additive, so parallel paper edges are allowed.
-/

namespace VTHam.Exits.Blue

open SimpleGraph Chvatal Chvatal.Access Chvatal.SwitchPath
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V}
  (M : Prepared G r E) (s : I → Bool)

def first (i : I) : V := (M.item i).access.snd

lemma first_edge (i : I) : (tap M i).graph.Adj (r i) (first M i) :=
  (M.item i).access.toSubgraph_adj_snd (Walk.not_nil_of_ne (M.access_free i))

lemma first_mem (i : I) : first M i ∈ (M.item i).vertices :=
  .inr ((tap M i).vertex_of_adj (first_edge M i).symm)

lemma first_injective : Function.Injective (first M) := by
  intro i j he
  have h : first M i ∈ (M.item j).vertices := he.symm ▸ first_mem M j
  exact M.unique (first_mem M i) h

lemma first_not_root (i : I) : first M i ∉ Set.range r := by
  rintro ⟨j, hj⟩
  have h : first M i ∈ (M.item j).vertices := hj ▸ (M.item j).start_mem
  have eq := M.unique (first_mem M i) h
  subst j
  exact (first_edge M i).ne hj

lemma first_used (i : I) : first M i ∉ M.remaining :=
  fun h ↦ h.1 ⟨i, first_mem M i⟩

lemma graph_first (i : I) : (graph M s).Adj (r i) (first M i) :=
  .inr (le_unionGraph (outer M) (.inl i) (first_edge M i))

lemma graph_root [Finite V] (i : I) (x : V) :
    (graph M s).Adj (r i) x ↔ first M i = x := by
  have ho := Set.ncard_le_one_iff_subsingleton.mp (root_degree M s i).le
  exact ⟨fun h ↦ ho (graph_first M s i) h, fun h ↦ h ▸ graph_first M s i⟩

/-- Keep just the actual edges between non-root vertices. -/
def realEdges : SimpleGraph V where
  Adj x y := (graph M s).Adj x y ∧ x ∉ Set.range r ∧ y ∉ Set.range r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

lemma real_le : realEdges M s ≤ graph M s := fun {_ _} e ↦ e.1

lemma real_neighbors {x : V} (hx : x ∉ Set.range r) :
    (realEdges M s).neighborSet x = (graph M s).neighborSet x \ Set.range r := by
  ext y
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx, h.2⟩⟩

lemma root_neighbors [Finite V] (x : V) :
    (graph M s).neighborSet x ∩ Set.range r = r '' {i | first M i = x} := by
  ext y
  constructor
  · rintro ⟨h, i, rfl⟩
    exact ⟨i, (graph_root M s i x).mp (show (graph M s).Adj x (r i) from h).symm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨((graph_root M s i x).mpr hi).symm, i, rfl⟩

/-- An incidence count independent of the way the roots were paired. -/
theorem real_degree [Finite V] {x : V} (hx : x ∉ Set.range r) :
    ((realEdges M s).neighborSet x).ncard + {i | first M i = x}.ncard =
      if x ∈ M.remaining then 0 else 2 := by
  let A := (graph M s).neighborSet x
  have card := Set.ncard_sdiff_add_ncard_of_subset
    (show A ∩ Set.range r ⊆ A from Set.inter_subset_left)
  have eq : A \ (A ∩ Set.range r) = A \ Set.range r := by ext; simp
  rw [eq] at card
  unfold A at card
  rw [root_neighbors, Set.ncard_image_of_injective _ (root_injective M),
    degree, ite_eq_right hx] at card
  rw [real_neighbors M s hx]
  exact card

variable (mate : I → I) (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i)

/-- One virtual edge for each pair of cut roots. -/
def virtualEdges (M : Prepared G r E) (mate : I → I)
    (inv : Function.Involutive mate) (free : ∀ i, mate i ≠ i) : SimpleGraph V where
  Adj x y := ∃ i, first M i = x ∧ first M (mate i) = y
  symm := ⟨by
    rintro _ _ ⟨i, rfl, rfl⟩
    exact ⟨mate i, rfl, by rw [inv i]⟩⟩
  loopless := ⟨by
    rintro _ ⟨i, rfl, h⟩
    exact free i (first_injective M h)⟩

lemma virtual_neighbors (x : V) :
    (virtualEdges M mate inv free).neighborSet x =
      (first M ∘ mate) '' {i | first M i = x} := by
  ext y
  rfl

/-- Real and virtual blue incidences together give degree two precisely
on the occupied reserve. No simplicity of their union is needed. -/
theorem blue_degree [Finite V] {x : V} (hx : x ∉ Set.range r) :
    ((realEdges M s).neighborSet x).ncard +
      ((virtualEdges M mate inv free).neighborSet x).ncard =
      if x ∈ M.remaining then 0 else 2 := by
  rw [virtual_neighbors, Set.ncard_image_of_injective _ ((first_injective M).comp inv.injective)]
  exact real_degree M s hx

/-- A prescribed mate edge gives the three-step paper walk, in any
host containing the access edges and these mate edges. -/
theorem virtual_route {H : SimpleGraph V}
    (ha : ∀ i, H.Adj (r i) (first M i)) (hm : ∀ i, H.Adj (r i) (r (mate i)))
    {x y : V} (h : (virtualEdges M mate inv free).Adj x y) :
    ∃ i, x = first M i ∧ y = first M (mate i) ∧
      H.Adj x (r i) ∧ H.Adj (r i) (r (mate i)) ∧ H.Adj (r (mate i)) y := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨i, rfl, rfl, (ha i).symm, hm i, ha _⟩

end VTHam.Exits.Blue
