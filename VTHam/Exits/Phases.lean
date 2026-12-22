import VTHam.Exits.LevelCount
import VTHam.Routing.Hall
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
A two-regular bipartite graph on a subset of the ambient type splits
into two ordinary matchings. Hall is applied to the whole support.
Keeping the images just of the positive side gives a single matching.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} [Finite V] {C : SimpleGraph V} {S : Set V}

def MatchingOn (H : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x, (H.neighborSet x).ncard = if x ∈ S then 1 else 0

namespace MatchingOn

lemma inside {H : SimpleGraph V} (h : MatchingOn H S) {x y : V} (e : H.Adj x y) : x ∈ S := by
  have pos := (Set.ncard_pos (H.neighborSet x).toFinite).mpr ⟨y, e⟩
  rw [h x] at pos
  split at pos <;> simp_all

lemma support {H : SimpleGraph V} (h : MatchingOn H S) : H.support = S := by
  ext x
  change (H.neighborSet x).Nonempty ↔ x ∈ S
  rw [← Set.ncard_pos (H.neighborSet x).toFinite, h x]
  split <;> simp_all

lemma unique {H : SimpleGraph V} (h : MatchingOn H S) {x : V} (hx : x ∈ S) :
    ∃! y, H.Adj x y := by
  let _ := Fintype.ofFinite V
  apply degree_eq_one_iff_existsUnique_adj.mp
  rw [← ncard_neighborSet, h, ite_eq_left hx]

lemma once {H : SimpleGraph V} (h : MatchingOn H S) {x y z : V}
    (e : H.Adj x y) (f : H.Adj x z) : y = z :=
  (h.unique (h.inside e)).unique e f

end MatchingOn

private lemma permutation (C : SimpleGraph V) (S : Set V)
    (deg : ∀ x ∈ S, (C.neighborSet x).ncard = 2)
    (inC : ∀ ⦃x y⦄, C.Adj x y → x ∈ S) :
    ∃ f : S → V, Function.Injective f ∧ Set.range f = S ∧ ∀ x, C.Adj x.val (f x) := by
  let L (x : S) := C.neighborSet x.val
  have hall (A : Set ↥S) : A.ncard ≤ (Routing.collect L A).ncard := by
    let R := Routing.collect L A
    let left (x : A) := Prod.mk x.val.val '' L x.val
    let right (v : V) := (fun u ↦ (u, v)) '' C.neighborSet v
    have dis : Pairwise (fun x y ↦ Disjoint (left x) (left y)) := by
      intro x y ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, eq⟩
      exact ne (Subtype.ext (Subtype.ext (congrArg Prod.fst eq.symm)))
    have full (x : A) : 2 ≤ (left x).ncard := by
      have inj : Function.Injective (Prod.mk x.val.val : V → V × V) :=
        fun _ _ h ↦ congrArg Prod.snd h
      rw [show left x = _ from rfl, Set.ncard_image_of_injective _ inj]
      exact (deg x.val.val x.val.property).ge
    have small (v) (hv : v ∈ R) : (right v).ncard ≤ 2 := by
      obtain ⟨x, _, e⟩ := hv
      exact (Set.ncard_image_le (Set.toFinite _)).trans
        (deg _ (inC (show C.Adj x.val v from e).symm)).le
    have sub : (⋃ x, left x) ⊆ ⋃ v : R, right v.val := by
      intro e he
      obtain ⟨x, v, hv, rfl⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨⟨v, x.val, x.property, hv⟩, x.val.val,
        (show C.Adj x.val.val v from hv).symm, rfl⟩
    have cap : (⋃ v : R, right v.val).ncard ≤ R.ncard * 2 := by
      let _ := Fintype.ofFinite ↥R
      refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
      have t := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ small (v : R).val v.property)
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Set.fintypeCard_eq_ncard] using t
    have bound := (ncard_disjoint_union left dis full).trans ((Set.ncard_le_ncard sub).trans cap)
    change A.ncard ≤ R.ncard
    omega
  obtain ⟨f, inj, hf⟩ := Routing.hall L hall
  have eq : Set.range f = S := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact inC (show C.Adj x.val (f x) from hf x).symm
    · rw [Set.ncard_range_of_injective inj]
      exact le_rfl
  exact ⟨f, inj, eq, hf⟩

theorem split_matchings (C : SimpleGraph V) (S : Set V)
    (deg : ∀ x ∈ S, (C.neighborSet x).ncard = 2)
    (inC : ∀ ⦃x y⦄, C.Adj x y → x ∈ S)
    (c : V → Bool) (opp : ∀ ⦃x y⦄, C.Adj x y → c x ≠ c y) :
    ∃ H L : SimpleGraph V, H ⊔ L = C ∧ Disjoint H L ∧ MatchingOn H S ∧ MatchingOn L S := by
  obtain ⟨f, inj, range, adj⟩ := permutation C S deg inC
  let D (x y : V) := ∃ i : S, i.val = x ∧ f i = y ∧ c i.val = true
  have valid {x y} (h : D x y) : C.Adj x y ∧ c x = true ∧ c y = false := by
    obtain ⟨i, rfl, rfl, hi⟩ := h
    exact ⟨adj i, hi, by have e := opp (adj i); cases he : c (f i) <;> simp_all⟩
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ D x y ∨ D y x
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (valid (Or.elim h id id)).1.ne rfl⟩ }
  have sub : H ≤ C := fun _ _ e ↦ e.elim (fun h ↦ (valid h).1) (fun h ↦ (valid h).1.symm)
  have uniq (x : V) : (H.neighborSet x).Subsingleton := by
    intro y hy z hz
    rcases hy with h | h <;> rcases hz with k | k
    · obtain ⟨i, rfl, rfl, _⟩ := h
      obtain ⟨j, e, rfl, _⟩ := k
      exact congrArg f (Subtype.ext e.symm)
    · exact (Bool.false_ne_true ((valid k).2.2.symm.trans (valid h).2.1)).elim
    · exact (Bool.false_ne_true ((valid h).2.2.symm.trans (valid k).2.1)).elim
    · obtain ⟨i, rfl, rfl, _⟩ := h
      obtain ⟨j, rfl, e, _⟩ := k
      exact congrArg Subtype.val (inj e.symm)
  have mat : MatchingOn H S := by
    intro x
    split
    next hx =>
      have some : (H.neighborSet x).Nonempty := by
        cases h : c x with
        | true => exact ⟨_, .inl ⟨⟨x, hx⟩, rfl, rfl, h⟩⟩
        | false =>
          obtain ⟨i, rfl⟩ := (show x ∈ Set.range f from range.ge hx)
          have h' := opp (adj i)
          exact ⟨_, .inr ⟨i, rfl, rfl, by cases he : c i.val <;> simp_all⟩⟩
      exact le_antisymm (Set.ncard_le_one_iff_subsingleton.mpr (uniq x))
        ((Set.ncard_pos (Set.toFinite _)).mpr some)
    next hx =>
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      exact Set.eq_empty_of_forall_notMem fun _ e ↦ hx (inC (sub e))
  refine ⟨H, C \ H, sup_sdiff_cancel_right sub, disjoint_sdiff_self_right, mat, ?_⟩
  intro x
  rw [neighborSet_sdiff]
  have h := Set.ncard_sdiff_add_ncard_of_subset
    (show H.neighborSet x ⊆ C.neighborSet x from fun _ e ↦ sub e)
  rw [mat] at h
  split
  next hx => rw [ite_eq_left hx, deg _ hx] at h; omega
  next hx =>
    have empty : C.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem fun _ e ↦ hx (inC e)
    rw [empty, Set.empty_sdiff, Set.ncard_empty]

end VTHam.Exits
