import VTHam.Join.Options
import VTHam.Join.Finish

/-!
# The final graph-theoretic implication in Section 12

All conditions refer to the original tables, ordinary cuts, gate pairs
and prepared switch apparatus. The state of a switch and the identity of
each selected gate are outputs of the proof.
-/

noncomputable section

namespace VTHam.Join

open SimpleGraph Chvatal Chvatal.Access
open scoped Classical

variable {V K I : Type*} [Fintype V] [DecidableEq V]
    {G A B C P : SimpleGraph V} {r : I → V} {E : Set V}
    {M : Prepared G r E} {X S : Finset V} {H L : K → SimpleGraph V}

structure Tables (M : Prepared G r E) (X S : Finset V) (P A B C : SimpleGraph V) : Prop where
  first : A.IsCycles
  second : B.IsCycles
  apart : Disjoint A.support B.support
  cuts : C ≤ A
  roots : C.support = Set.range r
  matching : ∀ v, C.degree v ≤ 1
  hit : Hit A C
  deleted : (↑X : Set V) ⊆ M.remaining
  cover : A.support ∪ B.support = Set.range r ∪ (M.remaining ∩ {v | v ∉ X})
  frozen : (↑S : Set V) ⊆ B.support
  trueA : A ≤ G
  trueB : B ≤ G ⊔ P
  exactB : ∀ x ∈ S, ∀ y ∈ S, B.Adj x y ↔ P.Adj x y

omit [DecidableEq V] in
private lemma cycle_degree_indicator {F : SimpleGraph V} (hf : F.IsCycles) (v : V) :
    F.degree v = if v ∈ F.support then 2 else 0 := by
  split
  next hv => exact (F.ncard_neighborSet v).symm.trans (hf ((F.mem_support).mp hv))
  next hv => exact (F.degree_eq_zero_iff_notMem_support _).mpr hv

omit [DecidableEq V] in
lemma Tables.on_first (ht : Tables M X S P A B C) {v : V}
    (h : v ∈ Set.range r) : v ∈ A.support :=
  support_mono ht.cuts (ht.roots.symm ▸ h)

omit [DecidableEq V] in
lemma Tables.forbidden_deleted (ht : Tables M X S P A B C) {v : V}
    (hv : v ∈ X) : v ∉ A.support ∪ B.support := by
  rw [ht.cover]
  rintro (hr | h)
  · exact free_not_root M (ht.deleted hv) hr
  · exact h.2 hv

omit [DecidableEq V] in
lemma Tables.frozen_free (ht : Tables M X S P A B C) : (↑S : Set V) ⊆ M.remaining := by
  intro v hv
  have hb := ht.frozen hv
  have hm : v ∈ A.support ∪ B.support := .inr hb
  rw [ht.cover] at hm
  rcases hm with hr | h
  · exact (Set.disjoint_left.mp ht.apart (ht.on_first hr) hb).elim
  · exact h.1

lemma Tables.degree (ht : Tables M X S P A B C) (v : V) :
    ((A \ C) ⊔ B).degree v =
      if v ∈ X then 0 else if v ∈ Set.range r then 1 else if v ∈ M.remaining then 2 else 0 := by
  have hd : Disjoint (A \ C) C := SimpleGraph.disjoint_left.mpr fun _ _ e => e.2
  have had : Disjoint (A \ C) B :=
    SimpleGraph.disjoint_left.mpr fun _ _ e f =>
      Set.disjoint_left.mp ht.apart e.1.left_mem_support f.left_mem_support
  have hc : C.degree v = if v ∈ Set.range r then 1 else 0 := by
    rw [← ht.roots]
    split
    next h =>
      have := ht.matching v
      have := (C.degree_pos_iff_mem_support v).mpr h
      omega
    next h => exact (C.degree_eq_zero_iff_notMem_support _).mpr h
  have ha := Target.disjoint_degree_add hd v
  rw [← ncard_neighborSet, sdiff_sup_self, sup_of_le_left ht.cuts, ncard_neighborSet,
      hc, cycle_degree_indicator ht.first] at ha
  rw [Target.disjoint_degree_add had, cycle_degree_indicator ht.second]
  by_cases hx : v ∈ X
  · have hn := ht.forbidden_deleted hx
    have hna : v ∉ A.support := fun h => hn (.inl h)
    have hnb : v ∉ B.support := fun h => hn (.inr h)
    rw [ite_eq_right hna] at ha
    rw [ite_eq_left hx, ite_eq_right hnb]
    omega
  rw [ite_eq_right hx]
  by_cases hr : v ∈ Set.range r
  · have hva := ht.on_first hr
    rw [ite_eq_left hva, ite_eq_left hr] at ha
    rw [ite_eq_left hr, ite_eq_right (Set.disjoint_left.mp ht.apart hva)]
    omega
  rw [ite_eq_right hr] at ha ⊢
  have hmem : v ∈ M.remaining ↔ v ∈ A.support ∪ B.support := by
    rw [ht.cover]
    simp [hr,hx]
  rw [hmem]
  by_cases hA : v ∈ A.support
  · have hB := Set.disjoint_left.mp ht.apart hA
    rw [ite_eq_left hA] at ha
    rw [ite_eq_left (show v ∈ A.support ∪ B.support from .inl hA), ite_eq_right hB]
    omega
  · rw [ite_eq_right hA] at ha
    have h0 : (A \ C).degree v = 0 := by omega
    simp [h0,hA]

/-- All new gate edges are true, and no frozen vertex belongs to a gate. -/
lemma Tables.exterior (ht : Tables M X S P A B C)
    (hf : GateFamily (A \ C) B H L) (hfresh : ∀ a, L a ≤ G)
    (hoff : ∀ a, Disjoint (H a).support (↑S : Set V))
    (U : Set K)
    (hroot : Rooted (opened (A \ C) B (bundle H U) (bundle L U))
      (A.support ∪ B.support) C.support) :
    Exterior M X S P (opened (A \ C) B (bundle H U) (bundle L U)) where
  deleted := ht.deleted
  prescribed := ht.frozen_free
  degree := fun v => by
    have hd := hf.opened_degree U v
    have hd' := ht.degree v
    simp only [← ncard_neighborSet] at hd hd' ⊢
    exact hd.trans hd'
  allowed := by
    rintro x y (⟨h,_⟩ | ⟨a,_,e⟩)
    · rcases h with he | he
      · exact Or.inl (ht.trueA he.1)
      · exact ht.trueB he
    · exact Or.inl (hfresh a e)
  induced := by
    intro x hx y hy
    constructor
    · rintro (⟨he,_⟩ | ⟨a,_,e⟩)
      · rcases he with ha | hb
        · exact (Set.disjoint_left.mp ht.apart ha.1.left_mem_support (ht.frozen hx)).elim
        · exact (ht.exactB x hx y hy).mp hb
      · have hmem : x ∈ (H a).support := by rw [hf.common]; exact e.left_mem_support
        exact (Set.disjoint_left.mp (hoff a) hmem hx).elim
    · intro hp
      refine .inl ⟨.inr ((ht.exactB x hx y hy).mpr hp),?_⟩
      rintro ⟨a,_,e⟩
      exact Set.disjoint_left.mp (hoff a) e.left_mem_support hx
  rooted := by
    rw [ht.cover,ht.roots] at hroot
    exact fun x hx => hroot x (.inr hx)

/-- From the two tables, the selected access apparatus and quantitative
bounds on the gates, obtain exactly the matching-case certificate. -/
theorem Tables.complete [Finite K] {W O : Type*} [Finite W] [Finite O]
    (ht : Tables M X S P A B C) (hs : Target.Supports S P)
    (hf : GateFamily (A \ C) B H L) (hfresh : ∀ a, L a ≤ G)
    (hoff : ∀ a, Disjoint (H a).support (↑S : Set V))
    (o : Options B H W O) {q k : ℕ} (hk : 2*q^2 + 2 < k)
    (large : ∀ i, k^2 ≤ {e | o.owner e = i}.ncard)
    (small : ∀ a, (H a).support.ncard ≤ q)
    (short : ∀ p, {a | visits (A \ C) H a p}.ncard ≤ k) :
    ∃ F, Target.Completion G X S P F := by
  obtain ⟨f,_,_,hroot,_⟩ := open_gates o ht.first ht.hit hf hk large small short
  exact (ht.exterior hf hfresh hoff (o.selected f) hroot).complete hs

/-- The same conclusion starting directly with the ordinary matching
and its disjoint free routes, without supplying an option list. -/
theorem Tables.complete_of_ordinary [Finite K] {O : SimpleGraph V} {free : Set V}
    (ht : Tables M X S P A B C) (hs : Target.Supports S P)
    (hf : GateFamily (A \ C) B H L) (hfresh : ∀ a, L a ≤ G)
    (hoff : ∀ a, Disjoint (H a).support (↑S : Set V))
    (routes : FreeRoutes B H free) (hsub : O ≤ B)
    (hm : ∀ v, (O.neighborSet v).ncard ≤ 1)
    (hfree : ∀ ⦃x y⦄, O.Adj x y → x ∈ free ∨ y ∈ free)
    {q k : ℕ} (hk : 2*q^2 + 2 < k)
    (large : ∀ v ∈ B.support, k^2 ≤ (onCycle B O v).ncard)
    (small : ∀ a, (H a).support.ncard ≤ q)
    (short : ∀ p, {a | visits (A \ C) H a p}.ncard ≤ k) :
    ∃ F, Target.Completion G X S P F := by
  obtain ⟨o,ho⟩ := ordinary_options routes hsub hm hfree large
  exact ht.complete hs hf hfresh hoff o hk ho small short

end VTHam.Join
