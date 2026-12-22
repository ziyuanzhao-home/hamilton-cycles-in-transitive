import VTHam.Join.Family
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Reading the gate hypotheses off alternating cycles -/

noncomputable section

namespace VTHam.Join

open SimpleGraph
open scoped Classical

variable {V K : Type*} {A B C D J : SimpleGraph V}

/-- New gate edges cannot coincide with a retained table edge. Such an
edge in B would join two B pairs. Such an edge in A would lie on an A
path with two different default pairs belonging to the same gate. -/
lemma fresh_of_sparse (apart : Disjoint A.support B.support) (sub : D ≤ A ⊔ B)
    (h : J.support ⊆ D.support) (once : SparseCuts A D)
    (iso : ∀ ⦃x y⦄, J.Adj x y → x ∈ B.support → y ∉ B.support) :
    Disjoint ((A ⊔ B) \ D) J := by
  have ha (x : V) (hx : x ∈ A.support) (hj : x ∈ J.support) :
      ∃ w, A.Adj x w ∧ D.Adj x w := by
    obtain ⟨w,hw⟩ := D.mem_support.mp (h hj)
    refine ⟨w,?_,hw⟩
    exact (show A.Adj x w ∨ B.Adj x w from sub hw).resolve_right
      fun e => Set.disjoint_left.mp apart hx e.left_mem_support
  apply SimpleGraph.disjoint_left.mpr
  rintro x y ⟨e,hn⟩ f
  rcases e with e | e
  · obtain ⟨u,hu,du⟩ := ha x e.left_mem_support f.left_mem_support
    obtain ⟨v,hv,dv⟩ := ha y e.right_mem_support f.right_mem_support
    have he := once hu du hv dv e.reachable
    have hy := ((Sym2.eq_iff.mp he).resolve_left (fun a => e.ne a.1)).2
    exact hn (hy ▸ du)
  · exact iso f e.left_mem_support e.right_mem_support

variable [Fintype V]

/-- On a cycle the complement of a perfect matching is again a perfect
matching, on exactly the vertices of the cycle. -/
lemma complement_pairing (hc : C.IsCycles) (hd : D ≤ C)
    (hm : ∀ x ∈ C.support, D.degree x = 1) :
    (C \ D).support = C.support ∧ D.support = C.support ∧
    (∀ x, D.degree x ≤ 1) ∧ (∀ x, (C \ D).degree x ≤ 1) := by
  have hdis : Disjoint (C \ D) D := SimpleGraph.disjoint_left.mpr fun _ _ e => e.2
  have heq : (C \ D) ⊔ D = C := by rw [sdiff_sup_self,sup_of_le_left hd]
  have hl : C \ D ≤ C := fun _ _ e => e.1
  have hj (x : V) (hx : x ∈ C.support) : (C \ D).degree x = 1 := by
    have hsum := Target.disjoint_degree_add hdis x
    have hc' := hc (C.mem_support.mp hx)
    have hd' := hm x hx
    simp only [← ncard_neighborSet,heq] at hsum hd' ⊢
    omega
  have perfect (F : SimpleGraph V) (h : F ≤ C) (hdeg : ∀ x ∈ C.support, F.degree x = 1) :
      F.support = C.support ∧ ∀ x, F.degree x ≤ 1 := by
    constructor
    · refine Set.Subset.antisymm (support_mono h) fun x hx => ?_
      exact (F.degree_pos_iff_mem_support x).mp (by rw [hdeg x hx]; exact Nat.zero_lt_one)
    · intro x
      by_cases hx : x ∈ C.support
      · exact (hdeg x hx).le
      · have h0 := (F.degree_eq_zero_iff_notMem_support x).mpr (fun hh => hx (support_mono h hh))
        omega
  have hD := perfect D hd hm
  have hJ := perfect (C \ D) hl (by simpa only [← ncard_neighborSet] using hj)
  refine ⟨hJ.1,hD.1,hD.2,?_⟩
  simpa only [← ncard_neighborSet] using hJ.2

/-- No separate collision, degree, or coverage test for flipped edges
is required. The nonconsecutive condition is tested directly on the
original gate cycles with their default pairs removed. -/
theorem GateFamily.of_cycles (C D : K → SimpleGraph V)
    (apart : Disjoint A.support B.support)
    (cycles : ∀ a, (C a).IsCycles) (sep : Separated C)
    (sub : ∀ a, D a ≤ C a) (hm : ∀ a x, x ∈ (C a).support → (D a).degree x = 1)
    (used : ∀ a, D a ≤ A ⊔ B) (once : ∀ a, SparseCuts A (D a))
    (iso : ∀ a ⦃x y⦄, (C a).Adj x y → ¬(D a).Adj x y → x ∈ B.support → y ∉ B.support) :
    GateFamily A B D (fun a => C a \ D a) := by
  have hp (a : K) := complement_pairing (cycles a) (sub a) (hm a)
  refine ⟨?_,used,?_,fun a => (hp a).2.1.trans (hp a).1.symm,fun a => (hp a).2.2.1,
    fun a => by simpa only [← ncard_neighborSet] using (hp a).2.2.2,
    fun a _ _ e => iso a e.1 e.2,once⟩
  · intro a b h
    rw [(hp a).2.1,(hp b).2.1]
    exact sep h
  · intro a
    refine fresh_of_sparse (J := C a \ D a) apart (used a) ?_ (once a) ?_
    · rw [(hp a).1,(hp a).2.1]
    · exact fun _ _ e => iso a e.1 e.2

end VTHam.Join
