import VTHam.Cuts.Span
import VTHam.Join.Options

/-!
The inputs to gate selection obtained from the two long-cycle estimates.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Cuts
open Join

variable {X V K : Type*} {T : Track X (Sym2 V)} {G J C O : SimpleGraph V}
  {H : K → SimpleGraph V} {m k : ℕ}

namespace Cells
variable (A : Cells T G J)

include A in
theorem hit (cov : T.Covered C.edgeSet m) : Hit G C := by
  intro v hv
  obtain ⟨x,hx⟩ := A.cover v hv
  obtain ⟨i,_,he⟩ := cov x
  rw [A.edge] at he
  exact ⟨_,_,A.reach_exit x hx i,A.adj _,he⟩

include A in
theorem many_ordinary [Finite V] (long : T.Long k) (all : ∀ x, T.edge x ∈ O.edgeSet) :
    ∀ v ∈ G.support, k ≤ (onCycle G O v).ncard := by
  intro v hv
  obtain ⟨x,hx⟩ := A.cover v hv
  let f (i : Fin k) : O.edgeSet := ⟨T.edge (T.go x i), all _⟩
  have hin (i : Fin k) : f i ∈ onCycle G O v :=
    ⟨_,_,A.edge _, A.reach_exit x hx i⟩
  let g (i : Fin k) : onCycle G O v := ⟨f i, hin i⟩
  have one : Function.Injective g := by
    intro i j h
    exact Fin.ext (T.distinct long x i.isLt.le j.isLt.le
      (congrArg (fun z ↦ z.val.val) h))
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ one

include A in
theorem visits_le (cov : T.Covered C.edgeSet m)
    (sep : Separated H) (off : ∀ b ⦃x y⦄, (H b).Adj x y → ¬J.Adj x y)
    (sm : 2*m ≤ k) (p : (G \ C).ConnectedComponent) :
    {b | visits (G \ C) H b p}.ncard ≤ k := by
  let B := {b | visits (G \ C) H b p}
  change B.ncard ≤ k
  by_cases nb : B.Nonempty
  · obtain ⟨_,v,w,hv,hw,_⟩ := nb
    obtain ⟨q,hq⟩ := enclose A cov hw.1.left_mem_support
    have read (b : B) : ∃ i : Fin q.len, T.edge (T.go q.start i) ∈ (H b.val).edgeSet := by
      obtain ⟨x,y,hx,h,ha⟩ := b.property
      have r : (G \ C).Reachable v x :=
        ConnectedComponent.exact ((p.mem_supp_iff v |>.mp hv).trans
          (p.mem_supp_iff x |>.mp hx).symm)
      obtain ⟨i,hi,e⟩ := q.locate A (q.close A hq r) h (off _ ha)
      exact ⟨⟨i,hi⟩, by change T.edge (T.go q.start i) ∈ _; rw [e]; exact ha⟩
    choose f hf using read
    have one : Function.Injective f := by
      intro b c e
      have hb := hf b
      have hc := hf c
      rw [e,A.edge] at hb
      rw [A.edge] at hc
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp (sep hne) ((H _).mem_edgeSet.mp hb).left_mem_support
        ((H _).mem_edgeSet.mp hc).left_mem_support
    have le := Nat.card_le_card_of_injective _ one
    rw [Nat.card_fin, Nat.card_coe_set_eq] at le
    exact le.trans (q.short.le.trans sm)
  · simp [Set.not_nonempty_iff_eq_empty.mp nb]

include A in
theorem once (cov : T.Covered C.edgeSet m) (sm : 2*m ≤ k)
    (off : ∀ ⦃x y⦄, O.Adj x y → ¬ J.Adj x y)
    (distinct : ∀ x i j, i < k → j < k →
      T.edge (T.go x i) ∈ O.edgeSet → T.edge (T.go x j) ∈ O.edgeSet → i = j) :
    SparseCuts (G \ C) O := by
  intro a b c d e f g h r
  obtain ⟨q,hq⟩ := enclose A cov e.1.left_mem_support
  obtain ⟨i,hi,ei⟩ := q.locate A hq e (off f)
  obtain ⟨j,hj,ej⟩ := q.locate A (q.close A hq r) g (off h)
  have le := q.short.le.trans sm
  have eq := distinct q.start i j (hi.trans_le le) (hj.trans_le le)
    (by rw [ei]; exact f) (by rw [ej]; exact h)
  rw [← ei, ← ej, eq]

end Cells
end VTHam.Cuts
