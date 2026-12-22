import VTHam.Join.Realize

/-! # Turning the physical matching into disjoint links -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Target
open scoped Classical

variable {V : Type*} {G F P T : SimpleGraph V} {U I : Set V}

/-- Endpoints U have one edge. Every interior vertex touches an
endpoint, so no cyclic component can hide in the interior. -/
structure Links (T : SimpleGraph V) (U I : Set V) : Prop where
  apart : Disjoint U I
  degree : ∀ x, valency T x = mass U x + 2 * mass I x
  exposed : ∀ x ∈ I, ∃ u ∈ U, T.Adj x u

lemma Links.degree_end (h : Links T U I) {x : V} (hx : x ∈ U) :
    valency T x = 1 := by simp [h.degree,mass,hx,Set.disjoint_left.mp h.apart hx]

lemma Links.degree_inside (h : Links T U I) {x : V} (hx : x ∈ I) :
    valency T x = 2 := by simp [h.degree,mass,hx,Set.disjoint_right.mp h.apart hx]

lemma Links.degree_other (h : Links T U I) {x : V} (hu : x ∉ U) (hi : x ∉ I) :
    valency T x = 0 := by simp [h.degree,mass,hu,hi]

variable [Fintype V]

lemma Links.bound (h : Links T U I) (x : V) : T.degree x ≤ 2 := by
  rw [← ncard_neighborSet]
  by_cases hu : x ∈ U
  · have hh := h.degree_end hu
    unfold valency at hh
    omega
  by_cases hi : x ∈ I
  · have hh := h.degree_inside hi
    unfold valency at hh
    omega
  · have hh := h.degree_other hu hi
    unfold valency at hh
    omega

lemma Links.acyclic (h : Links T U I) : T.IsAcyclic := by
  intro v p hp
  have on (x : V) (hx : x ∈ p.support) : x ∈ I := by
    have hn := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hx] at hn
    by_contra hi
    by_cases hu : x ∈ U
    · have hh := h.degree_end hu
      unfold valency at hh
      omega
    · have hh := h.degree_other hu hi
      unfold valency at hh
      omega
  obtain ⟨u,hu,he⟩ := h.exposed v (on v p.start_mem_support)
  have heq : p.toSubgraph.neighborSet v = T.neighborSet v := by
    refine Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset v) ?_
    rw [hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support,ncard_neighborSet]
    exact h.bound v
  have hadj : p.toSubgraph.Adj v u := (Set.ext_iff.mp heq u).mpr he
  have hv : u ∈ p.support := by rw [← p.mem_verts_toSubgraph]; exact hadj.snd_mem
  exact Set.disjoint_left.mp h.apart hu (on u hv)

lemma Links.forest (h : Links T U I) : LinearForest Finset.univ T :=
  ⟨fun _ _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩,h.acyclic,h.bound⟩

/-- The links pair every designated endpoint and no other vertex. -/
lemma Links.paired (h : Links T U I) : valency (endPairs T) = mass U := by
  funext x
  have hd := h.forest.endPairs_degree x
  have hv : valency T x = T.degree x := by rw [valency,ncard_neighborSet]
  simp only [valency,ncard_neighborSet,hd,mass]
  by_cases hu : x ∈ U
  · have := h.degree_end hu
    simp [hu, show T.degree x = 1 from by omega]
  · have hn : T.degree x ≠ 1 := by
      by_cases hi : x ∈ I
      · have := h.degree_inside hi
        omega
      · have := h.degree_other hu hi
        omega
    simp [hu,hn]

lemma valency_sup (hd : Disjoint F P) (x : V) :
    valency (F ⊔ P) x = valency F x + valency P x := by
  rw [valency,valency,valency,neighborSet_sup,
    Set.ncard_union_eq (disjoint_neighborSet.mpr hd x),Nat.cast_add]

/-- The supplied matching P may be virtual. After inserting it, the
induced graph on the whole interior is exactly P. -/
theorem restore_pairs {d : V → ℤ} (h : Realized G U d F)
    (sep : Disjoint U I) (inside : P.support ⊆ I)
    (small : ∀ v, valency P v ≤ 1)
    (debit : ∀ v, d v + valency P v = 2 * mass I v) :
    Links (F ⊔ P) U I ∧ (F ⊔ P) ≤ G ⊔ P ∧
      ∀ x ∈ I, ∀ y ∈ I, (F ⊔ P).Adj x y ↔ P.Adj x y := by
  have off (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) : ¬F.Adj x y :=
    fun e => (h.contact e).elim (Set.disjoint_right.mp sep hx) (Set.disjoint_right.mp sep hy)
  have hd : Disjoint F P := SimpleGraph.disjoint_left.mpr fun x y e f =>
    off x (inside f.left_mem_support) y (inside f.right_mem_support) e
  refine ⟨⟨sep,?_,?_⟩,sup_le_sup h.allowed le_rfl,
    fun x hx y hy => or_iff_right (off x hx y hy)⟩
  · intro v
    rw [valency_sup hd,h.degree,add_assoc,debit]
  · intro v hv
    have he := debit v
    rw [mass,ite_eq_left hv] at he
    have := small v
    obtain ⟨x,hx,e⟩ := h.exposed (Set.disjoint_right.mp sep hv) (by omega)
    exact ⟨x,hx,.inl e⟩

end VTHam.Join.Cancel
