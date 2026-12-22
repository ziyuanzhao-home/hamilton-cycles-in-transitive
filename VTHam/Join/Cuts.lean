import VTHam.Join.Gates
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Ordinary cuts of the first table -/

noncomputable section

namespace VTHam.Join

open SimpleGraph
open scoped Classical

variable {V : Type*} {H A B C D J : SimpleGraph V}

lemma reachable_mem_closed {U : Set V}
    (closed : ∀ ⦃x y⦄, x ∈ U → H.Adj x y → y ∈ U)
    {v w : V} (h : H.Reachable v w) (hv : v ∈ U) : w ∈ U := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hv
  | cons e _ ih => exact ih (closed hv e)

variable [Fintype V]

/-- A residual cycle would have to contain every edge in its old
component, including a cut edge. -/
lemma acyclic_after_hit (hc : H.IsCycles) (hit : Hit H C) : (H \ C).IsAcyclic := by
  intro v p hp
  have hle : H \ C ≤ H := fun {_ _} e => e.1
  let q := p.mapLe hle
  have hq : q.IsCycle := hp.map (f := .ofLE hle) Function.injective_id
  have closed : ∀ ⦃x y⦄, x ∈ q.toSubgraph.verts → H.Adj x y → y ∈ q.toSubgraph.verts :=
    fun {_ y} hx e => q.toSubgraph.edge_vert
      ((hq.adj_toSubgraph_iff_of_isCycles hc hx y).mpr e).symm
  obtain ⟨x,y,hvx,hxy,hcut⟩ := hit v (q.adj_snd hq.not_nil).left_mem_support
  have hx := reachable_mem_closed closed hvx q.start_mem_verts_toSubgraph
  have hqxy := (hq.adj_toSubgraph_iff_of_isCycles hc hx y).mpr hxy
  have hp' : p.toSubgraph.Adj x y := (Walk.adj_toSubgraph_mapLe hle).mp hqxy
  exact (p.toSubgraph.adj_sub hp').2 hcut

lemma cycles_degree_le (hc : H.IsCycles) (v : V) : H.degree v ≤ 2 := by
  by_cases h : 0 < H.degree v
  · rw [← ncard_neighborSet, hc (degree_pos_iff_nonempty.mp h)]
  · omega

lemma cut_leaf_is_root (hc : H.IsCycles) (v : V) (h : (H \ C).degree v = 1) :
    v ∈ C.support := by
  obtain ⟨w,e,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h
  obtain ⟨u,hu,hu'⟩ := hc.other_adj_of_adj e.1
  by_contra hn
  have hvu : ¬ C.Adj v u := fun he => hn he.left_mem_support
  exact hu (huniq u ⟨hu',hvu⟩).symm

/-- The first-table path hypotheses follow just from a 2-factor with at
least one ordinary cut on each component. -/
theorem rooted_opened_of_cycles (hc : H.IsCycles) (hit : Hit H C)
    (hs : SparseCuts (H \ C) D) (hh : Hit B D) (hi : IntoFirst (H \ C) B D J) :
    Rooted (opened (H \ C) B D J) (H.support ∪ B.support) C.support := by
  have hle : H \ C ≤ H := fun {_ _} e => e.1
  have hdeg (v : V) : (H \ C).degree v ≤ 2 :=
    (degree_le_of_le hle).trans (cycles_degree_le hc v)
  have hr := rooted_opened (R := C.support) (acyclic_after_hit hc hit)
    (by simpa only [← ncard_neighborSet] using hdeg)
    (by simpa only [← ncard_neighborSet] using (cut_leaf_is_root (C := C) hc)) hs hh hi
  intro v hv
  apply hr
  rcases hv with hv | hv
  · obtain ⟨w,e⟩ := (H.mem_support).mp hv
    by_cases hm : C.Adj v w
    · exact .inr hm.left_mem_support
    · exact .inl (.inl ((H \ C).mem_support.mpr ⟨w,e,hm⟩))
  · exact .inl (.inr hv)

end VTHam.Join
