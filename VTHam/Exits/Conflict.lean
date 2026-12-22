import Chvatal.Conflict
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
The partition form of the conflict-free spanning tree theorem, and
its consequence for lists. Both use the exchange theorem of CFS in
Chvatal.Conflict. A label counts towards its own obstruction bound.
-/

namespace VTHam.Exits

open Chvatal.Conflict Finset
open scoped Classical

variable {A E I : Type*}

/-- A lower bound on the number of labels with first endpoint in a class,
summed over disjoint classes. -/
lemma count_fibers [Finite E] [Fintype I] (S : Set E) (f : E → I)
    (B : Finset I) (d : ℕ)
    (h : ∀ i ∈ B, d ≤ {e | e ∈ S ∧ f e = i}.ncard) :
    B.card * d ≤ S.ncard := by
  let := Fintype.ofFinite E
  rw [Set.ncard_eq_toFinset_card' S, ← Nat.mul_one S.toFinset.card]
  apply card_mul_le_card_mul (fun i e ↦ f e = i)
  · intro i hi
    rw [← Set.ncard_coe_finset]
    refine (h _ hi).trans (Set.ncard_le_ncard ?_)
    exact fun e he ↦ (mem_bipartiteAbove _).mpr
      ⟨Set.mem_toFinset.mpr he.1, he.2⟩
  · intro e _
    apply card_le_one.mpr
    intro i hi j hj
    exact ((mem_bipartiteBelow _).mp hi).2.symm.trans ((mem_bipartiteBelow _).mp hj).2

/-- CFS's conflict graph has no loops. The local budget includes the label itself. -/
def ClosedBound (C : Conflicts E) (D : ℕ) : Prop :=
  ∀ e, {f | f = e ∨ C.rel f e}.ncard ≤ D

/-- Count edges between different parts, with parallel edges counted separately. -/
def Across (L : Multigraph A E) {K : Type*} (f : A → K) : Set E :=
  {e | f (L.src e) ≠ f (L.dst e)}

def DensePartitions (L : Multigraph A E) (D : ℕ) : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ f : A → Fin p, Function.Surjective f →
    2 * D * (p - 1) < (Across L f).ncard

private lemma unsafe_bound [Fintype E] {C : Conflicts E} {D : ℕ}
    (h : ClosedBound C D) (H : Finset (E × E)) :
    {e | ¬ C.Safe H e}.ncard ≤ 2 * D * H.card := by
  let N (e : E) := {f | f = e ∨ C.rel f e}
  let B (p : E × E) := (N p.1 ∪ N p.2).toFinset
  have hb (p : E × E) : (B p).card ≤ 2 * D := by
    change (N p.1 ∪ N p.2).toFinset.card ≤ _
    rw [← Set.ncard_eq_toFinset_card', two_mul]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h _) (h _))
  have sub : {e | ¬ C.Safe H e} ⊆ (H.biUnion B : Set E) := by
    intro e he
    by_contra h'
    apply he
    intro p hp
    have hn : e ∉ N p.1 ∪ N p.2 := fun hmem ↦ h' (mem_biUnion.mpr
      ⟨p, hp, Set.mem_toFinset.mpr hmem⟩)
    exact ⟨fun h ↦ hn (.inl (.inl h)), fun h ↦ hn (.inl (.inr h)),
      fun h ↦ hn (.inr (.inl h)), fun h ↦ hn (.inr (.inr h))⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [Set.ncard_coe_finset, mul_comm (2 * D)]
  exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun p _ ↦ hb p)).trans_eq
    (smul_eq_mul _ _))

section Tree

variable [Fintype A] [Fintype E] {L : Multigraph A E} {D : ℕ}

private lemma across_components (h : DensePartitions L D)
    (F : Finset E) (many : 1 < L.count F) :
    2 * D * (L.count F - 1) < {e | e ∉ F}.ncard := by
  let c : A → Fin (L.count F) := (Fintype.equivFin _) ∘ L.comp F
  have hc : Function.Surjective c :=
    (Fintype.equivFin _).surjective.comp (L.comp_surjective F)
  refine (h _ many c hc).trans_le (Set.ncard_le_ncard ?_)
  intro e he hmem
  exact he (congrArg (Fintype.equivFin _) (L.comp_eq.mpr (.edge hmem)))

/-- Conflict-free spanning tree from the strict partition inequality. -/
theorem conflict_tree (L : Multigraph A E) (C : Conflicts E)
    (bd : ClosedBound C D) (dense : DensePartitions L D) :
    ∃ F, L.IsSpanningForest F ∧ C.Free F ∧ ∀ a b, L.Linked F a b := by
  have one : L.count univ ≤ 1 := by
    by_contra! h
    have h' := across_components dense univ h
    simp at h'
  have linked (a b) : L.Linked univ a b := by
    have : Subsingleton (L.Components univ) := Fintype.card_le_one_iff_subsingleton.mp one
    exact L.comp_eq.mp (Subsingleton.elim _ _)
  have del (H : Finset (E × E)) (_ : C.Valid H) :
      L.count (C.remaining H) ≤ L.count univ + H.card := by
    by_cases ha : Nonempty A
    · have pos : 0 < L.count univ := Fintype.card_pos_iff.mpr
        ⟨L.comp univ ha.some⟩
      by_contra! h
      have h' := across_components dense (C.remaining H) (by omega)
      have sub : {e | e ∉ C.remaining H} ⊆ {e | ¬ C.Safe H e} :=
        fun e hn he ↦ hn (mem_filter.mpr ⟨mem_univ _, he⟩)
      have hh := h'.trans_le ((Set.ncard_le_ncard sub).trans (unsafe_bound bd H))
      exact hh.not_ge (Nat.mul_le_mul_left _ (by omega))
    · have : IsEmpty A := not_nonempty_iff.mp ha
      have h := L.count_mono (empty_subset (C.remaining H))
      rw [L.count_empty, Fintype.card_eq_zero] at h
      omega
  obtain ⟨F, hf, free⟩ := L.exists_conflict_free_spanning_forest C del
  exact ⟨F, hf, free, fun a b ↦ hf.spans (linked a b)⟩

end Tree


/-- Represent lists by stars, with one parallel edge for each option. -/
theorem conflict_choice [Finite I] [Finite E] (list : E → I)
    (C : Conflicts E) {D : ℕ} (bd : ClosedBound C D)
    (large : ∀ i, 2 * D < {e | list e = i}.ncard) :
    ∃ choose : I → E, (∀ i, list (choose i) = i) ∧
      ∀ i j, ¬ C.rel (choose i) (choose j) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite I
  let L : Multigraph (Option I) E := ⟨fun e ↦ some (list e), fun _ ↦ none⟩
  have dense : DensePartitions L D := by
    intro p hp f hf
    let B := (univ : Finset (Fin p)).erase (f none)
    have b : B.card = p - 1 := by simp [B]
    have h (i) (hi : i ∈ B) :
        2 * D + 1 ≤ {e | e ∈ Across L f ∧ f (some (list e)) = i}.ncard := by
      have hn := (mem_erase.mp hi).1
      obtain ⟨_ | a, ha⟩ := hf i
      · exact (hn ha.symm).elim
      refine (large a).trans_le (Set.ncard_le_ncard ?_)
      intro e he
      have eq : f (some (list e)) = i := by rw [show list e = a from he, ha]
      exact ⟨fun hc ↦ hn (eq.symm.trans hc), eq⟩
    have hc := count_fibers (Across L f) (fun e ↦ f (some (list e))) B _ h
    rw [b, Nat.mul_add, Nat.mul_one, mul_comm (p - 1) (2 * D)] at hc
    omega
  obtain ⟨F, _, free, linked⟩ := conflict_tree L C bd dense
  have exists_edge (i : I) : ∃ e ∈ F, list e = i := by
    by_contra! hn
    let test : Option I → Prop := fun a ↦ a = some i
    have eq := (linked (some i) none).map_eq test (by
      intro e he
      change (some (list e) = some i) = (none = some i)
      simp [hn e he])
    have he : (none : Option I) = some i := Eq.mp eq rfl
    cases he
  choose choose hc hs using exists_edge
  exact ⟨choose, hs, fun i j ↦ free _ (hc i) _ (hc j)⟩

end VTHam.Exits
