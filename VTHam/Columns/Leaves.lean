import Chvatal.Switches

/-!
No connected component of maximum degree two can contain three
distinct leaves. We use this locally, before adjoining the matching
on the short cycles.
-/
noncomputable section
open Set SimpleGraph Chvatal
open scoped Classical
namespace VTHam.Columns
variable {V : Type*} [Finite V] {J : SimpleGraph V}

lemma two_leaves (hi : ∀ x, (J.neighborSet x).ncard ≤ 2)
    {a b c : V} (da : (J.neighborSet a).ncard ≤ 1)
    (db : (J.neighborSet b).ncard ≤ 1) (dc : (J.neighborSet c).ncard ≤ 1)
    (ne : a ≠ b) (hab : J.Reachable a b) (hac : J.Reachable a c) :
    c = a ∨ c = b := by
  obtain ⟨q⟩ := hab
  let p : SwitchPath J := ⟨a,b,q.toPath.val,q.toPath.property,ne⟩
  have full (x) (hx : x ∈ p.vertices) : J.neighborSet x = p.graph.neighborSet x := by
    symm
    refine Set.eq_of_subset_of_ncard_le
      (fun _ e ↦ p.walk.toSubgraph.spanningCoe_le e) ?_
    by_cases he : x ∈ p.ends
    · rw [p.degree_end he]
      rcases he with rfl|rfl
      · exact da
      · exact db
    · rw [p.degree_internal hx he]
      exact hi x
  have mem : c ∈ p.vertices := by
    rw [reachable_iff_reflTransGen] at hac
    clear dc
    induction hac with
    | refl => exact p.ends_subset (.inl rfl)
    | tail _ e ih => exact p.vertex_of_adj (Adj.symm ((Set.ext_iff.mp (full _ ih) _).mp e))
  change c ∈ p.ends
  by_contra hn
  rw [full _ mem, p.degree_internal mem hn] at dc
  omega

end VTHam.Columns
