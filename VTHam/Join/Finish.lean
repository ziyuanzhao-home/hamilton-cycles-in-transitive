import VTHam.Join.Flip
import VTHam.Target.Necessity

/-! # Completing an opened pair of tables on the original vertex type -/

noncomputable section

namespace VTHam.Join

open SimpleGraph Chvatal Chvatal.Access
open VTHam.Exits
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V]
    {G P T : SimpleGraph V} {r : I → V} {E : Set V}
    {M : Prepared G r E} {X S : Finset V}

/-- Data checked on the opened graph before choosing the switch state.
The graph contains the prescription and has one free incidence at each
root. Each free, undeleted vertex reaches some root. -/
structure Exterior (M : Prepared G r E) (X S : Finset V) (P T : SimpleGraph V) : Prop where
  deleted : (↑X : Set V) ⊆ M.remaining
  prescribed : (↑S : Set V) ⊆ M.remaining
  allowed : T ≤ G ⊔ P
  induced : ∀ x ∈ S, ∀ y ∈ S, T.Adj x y ↔ P.Adj x y
  degree : ∀ x, T.degree x =
    if x ∈ X then 0 else if x ∈ Set.range r then 1 else if x ∈ M.remaining then 2 else 0
  rooted : Rooted T (M.remaining ∩ {x | x ∉ X}) (Set.range r)

omit [Fintype V] [DecidableEq V] in
lemma root_not_free (M : Prepared G r E) (i : I) : r i ∉ M.remaining :=
  fun h => h.1 ⟨i,(M.item i).start_mem⟩

omit [Fintype V] [DecidableEq V] in
lemma free_not_root (M : Prepared G r E) {x : V} (h : x ∈ M.remaining) :
    x ∉ Set.range r := by
  rintro ⟨i,rfl⟩
  exact root_not_free M i h

omit [DecidableEq V] in
lemma blue_unused (M : Prepared G r E) (s : I → Bool) {x : V} (h : x ∈ M.remaining) :
    (Blue.graph M s).degree x = 0 := by
  rw [← ncard_neighborSet, Blue.degree, ite_eq_right (free_not_root M h), ite_eq_left h]

lemma Exterior.disjoint (ht : Exterior M X S P T) (s : I → Bool) :
    Disjoint (Blue.graph M s) T := by
  apply SimpleGraph.disjoint_left.mpr
  have root {x y : V} (h : (Blue.graph M s).Adj x y) (e : T.Adj x y) : x ∈ Set.range r := by
    have hn : x ∉ M.remaining := fun hm => h.degree_pos_left.ne' (blue_unused M s hm)
    by_contra hr
    have hd := e.degree_pos_left
    rw [ht.degree, ite_eq_right hr, ite_eq_right hn] at hd
    split at hd <;> omega
  intro x y h e
  obtain ⟨i,rfl⟩ := root h e
  have he := (Blue.graph_root M s i y).mp h
  exact Blue.first_not_root M i (he.symm ▸ root h.symm e.symm)

lemma Exterior.factor_degree (ht : Exterior M X S P T) (s : I → Bool) (x : V) :
    (factor M T s).degree x = if x ∈ X then 0 else 2 := by
  rw [factor, Target.disjoint_degree_add (ht.disjoint s), ht.degree]
  by_cases hx : x ∈ X
  · simp only [hx, ite_true, blue_unused M s (ht.deleted hx)]
  · rw [← ncard_neighborSet, Blue.degree]
    by_cases hr : x ∈ Set.range r <;> by_cases hf : x ∈ M.remaining <;> simp [hx,hr,hf]

lemma Exterior.factor_cycles (ht : Exterior M X S P T) (s : I → Bool) :
    (factor M T s).IsCycles := by
  intro x hx
  have hp : 0 < (factor M T s).degree x := degree_pos_iff_nonempty.mpr hx
  rw [ncard_neighborSet, ht.factor_degree]
  rw [ht.factor_degree] at hp
  by_cases h : x ∈ X
  · rw [ite_eq_left h] at hp
    omega
  · exact ite_eq_right h

/-- The old prescription survives even if its edges are virtual and deleted
vertices are present in the ambient type. -/
theorem Exterior.complete (ht : Exterior M X S P T) (hs : Target.Supports S P) :
    ∃ F, Target.Completion G X S P F := by
  obtain ⟨s,hconn⟩ := connect_active M T ht.rooted ht.factor_cycles
  refine ⟨factor M T s \ P, Target.completion_of_factor hs ?_ ?_ ?_ ?_ hconn⟩
  · exact sup_le (le_sup_of_le_left (Blue.graph_le M s)) ht.allowed
  · intro x hx hdel
    have hp := ((factor M T s).degree_pos_iff_mem_support x).mpr hx
    rw [ht.factor_degree, ite_eq_left hdel] at hp
    omega
  · intro x hx y hy
    have hblue : ¬ (Blue.graph M s).Adj x y :=
      fun e => e.degree_pos_left.ne' (blue_unused M s (ht.prescribed hx))
    rw [factor, sup_adj, or_iff_right hblue]
    exact ht.induced _ hx _ hy
  · intro x hx
    rw [ht.factor_degree, ite_eq_right hx]

end VTHam.Join
