import VTHam.Target.Parity

/-!
# Opening gates

A is the forest obtained by cutting ordinary edges in the first table.
B is still a union of cycles. D contains all default pairs in the chosen
gates and J contains all their flipped pairs. No connectivity hypothesis
is imposed on the graph after flipping.
-/

noncomputable section

namespace VTHam.Join

open SimpleGraph
open scoped Classical

variable {V : Type*} {A B D J : SimpleGraph V} {R : Set V}

def Rooted (H : SimpleGraph V) (U R : Set V) : Prop :=
  ∀ v ∈ U, ∃ r ∈ R, H.Reachable v r

/-- In each component of A at most one edge is deleted, with both
orientations counted as the same edge. -/
def SparseCuts (A D : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d⦄, A.Adj a b → D.Adj a b → A.Adj c d → D.Adj c d →
    A.Reachable a c → s(a,b) = s(c,d)

/-- Every component of B containing an edge loses a default pair. -/
def Hit (B D : SimpleGraph V) : Prop :=
  ∀ v ∈ B.support, ∃ x y, B.Reachable v x ∧ B.Adj x y ∧ D.Adj x y

/-- The local consequence of nonconsecutive B-pairs on each gate. -/
def IntoFirst (A B D J : SimpleGraph V) : Prop :=
  ∀ ⦃v w⦄, B.Adj v w → D.Adj v w → ∃ a ∈ A.support, J.Adj v a

def opened (A B D J : SimpleGraph V) : SimpleGraph V := ((A ⊔ B) \ D) ⊔ J

/-- Follow the old walk up to its first missing edge, if any. -/
lemma first_missing {v w : V} (h : B.Reachable v w) (D : SimpleGraph V) :
    (B \ D).Reachable v w ∨
      ∃ x y, (B \ D).Reachable v x ∧ B.Adj x y ∧ D.Adj x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl .rfl
  | @cons x y z e _ ih =>
    by_cases he : D.Adj x y
    · exact Or.inr ⟨x,y,.rfl,e,he⟩
    have hxy : (B \ D).Reachable x y := Adj.reachable ⟨e,he⟩
    rcases ih with hw | ⟨a,b,ha,hb,hd⟩
    · exact .inl (hxy.trans hw)
    · exact .inr ⟨a,b,hxy.trans ha,hb,hd⟩

lemma Hit.reaches_cut (hh : Hit B D) {v : V} (hv : v ∈ B.support) :
    ∃ x y, (B \ D).Reachable v x ∧ B.Adj x y ∧ D.Adj x y := by
  obtain ⟨x,y,h,e,f⟩ := hh v hv
  rcases first_missing h D with hx | hm
  · exact ⟨x,y,hx,e,f⟩
  · exact hm

variable [Fintype V]

private lemma degree_one_if_all_lost (hs : SparseCuts A D) {v : V} (hv : v ∈ A.support)
    (h : ∀ w, A.Adj v w → D.Adj v w) : A.degree v = 1 := by
  obtain ⟨w,hw⟩ := (A.mem_support).mp hv
  refine degree_eq_one_iff_existsUnique_adj.mpr ⟨w,hw,fun z hz => ?_⟩
  have he := hs hz (h z hz) hw (h w hw) .rfl
  exact ((Sym2.eq_iff.mp he).resolve_right (fun h' => hw.ne h'.1)).2

private lemma lost_at_new_leaf {v : V} (hv : (A \ D).degree v = 1) (hn : A.degree v ≠ 1) :
    ∃ w, A.Adj v w ∧ D.Adj v w := by
  by_contra! hall
  obtain ⟨w,hw,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  exact hn (degree_eq_one_iff_existsUnique_adj.mpr
    ⟨w,hw.1,fun z hz => huniq z ⟨hz,hall z hz⟩⟩)

omit [Fintype V] in
/-- An original forest edge cannot still join reachable vertices after
being removed, even if other edges are removed simultaneously. -/
lemma cut_separates (ht : A.IsAcyclic) {v w : V} (he : A.Adj v w) (hd : D.Adj v w) :
    ¬(A \ D).Reachable v w := by
  have hb := isAcyclic_iff_forall_adj_isBridge.mp ht he
  have hle : A \ D ≤ A.deleteEdges {s(v,w)} := by
    intro x y e
    rw [deleteEdges_adj]
    refine ⟨e.1,fun h => e.2 ?_⟩
    exact (adj_congr_of_sym2 (G := D) (Set.mem_singleton_iff.mp h)).mpr hd
  exact fun h => isBridge_iff.mp hb (h.mono hle)

/-- A component of the new forest which is not an isolated root has two
ends. If both were new, their lost edges would be the same old edge,
which is a bridge. -/
theorem rooted_after_sparse_cuts (ht : A.IsAcyclic) (hm : ∀ v, A.degree v ≤ 2)
    (hr : ∀ v, A.degree v = 1 → v ∈ R) (hs : SparseCuts A D) :
    Rooted (A \ D) A.support R := by
  intro v hv
  by_cases hvR : v ∈ R
  · exact ⟨v,hvR,.rfl⟩
  have hpos : 0 < (A \ D).degree v := by
    rw [degree_pos_iff_exists_adj]
    by_contra! h
    apply hvR
    apply hr
    apply degree_one_if_all_lost hs hv
    intro w e
    by_contra hn
    exact h w ⟨e,hn⟩
  have hle : A \ D ≤ A := fun {_ _} e => e.1
  have hforest : Target.LinearForest Finset.univ (A \ D) :=
    ⟨fun {_ _} _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ht.anti hle,
      fun x => by
        have hx : (A \ D).degree x ≤ 2 := (degree_le_of_le hle).trans (hm x)
        simpa only [← ncard_neighborSet] using hx⟩
  obtain ⟨a,b,hab,ha,hb,hva,hvb,_⟩ := hforest.ends (v := v) (by
    simpa only [← ncard_neighborSet] using hpos)
  by_cases ha' : A.degree a = 1
  · exact ⟨a,hr a ha',hva⟩
  by_cases hb' : A.degree b = 1
  · exact ⟨b,hr b hb',hvb⟩
  obtain ⟨x,hx,dx⟩ := lost_at_new_leaf (D := D) (v := a)
    (by simpa only [← ncard_neighborSet] using ha) ha'
  obtain ⟨y,hy,dy⟩ := lost_at_new_leaf (D := D) (v := b)
    (by simpa only [← ncard_neighborSet] using hb) hb'
  have hab' := hva.symm.trans hvb
  have he := hs hx dx hy dy (hab'.mono hle)
  have hxb : x = b := ((Sym2.eq_iff.mp he).resolve_left (fun h => hab h.1)).2
  subst x
  exact (cut_separates ht hx dx hab').elim

/-- Every old vertex reaches a root after all selected gates flip.
No ordering of the B segments or orientation of either table is needed. -/
theorem rooted_opened (ht : A.IsAcyclic) (hm : ∀ v, (A.neighborSet v).ncard ≤ 2)
    (hr : ∀ v, (A.neighborSet v).ncard = 1 → v ∈ R) (hs : SparseCuts A D)
    (hh : Hit B D) (hi : IntoFirst A B D J) :
    Rooted (opened A B D J) (A.support ∪ B.support ∪ R) R := by
  have hA : A \ D ≤ opened A B D J :=
    fun {_ _} e => Or.inl ⟨Or.inl e.1,e.2⟩
  have hB : B \ D ≤ opened A B D J :=
    fun {_ _} e => Or.inl ⟨Or.inr e.1,e.2⟩
  have hJ : J ≤ opened A B D J := le_sup_right
  have hroot := rooted_after_sparse_cuts ht (by simpa only [ncard_neighborSet] using hm)
    (R := R) (by simpa only [ncard_neighborSet] using hr) hs
  rintro v ((hv | hv) | hv)
  · obtain ⟨r,hR,h⟩ := hroot v hv
    exact ⟨r,hR,h.mono hA⟩
  · obtain ⟨x,y,hvx,he,hd⟩ := hh.reaches_cut hv
    obtain ⟨a,ha,hxa⟩ := hi he hd
    obtain ⟨r,hR,har⟩ := hroot a ha
    exact ⟨r,hR,(hvx.mono hB).trans ((hxa.reachable.mono hJ).trans (har.mono hA))⟩
  · exact ⟨v,hv,.rfl⟩

/-- The replacement preserves every degree. It suffices to check that the
flipped pairs avoid all retained edges and have the same incidence counts. -/
theorem opened_degree (hd : D ≤ A ⊔ B) (hj : Disjoint ((A ⊔ B) \ D) J)
    (heq : ∀ v, J.degree v = D.degree v) (v : V) :
    (opened A B D J).degree v = (A ⊔ B).degree v := by
  have hdis : Disjoint ((A ⊔ B) \ D) D :=
    SimpleGraph.disjoint_left.mpr fun _ _ e => e.2
  unfold opened
  have hJ : (J.neighborSet v).ncard = (D.neighborSet v).ncard := by
    rw [ncard_neighborSet, ncard_neighborSet, heq]
  rw [← ncard_neighborSet, neighborSet_sup, Set.ncard_union_eq (disjoint_neighborSet.mpr hj v),
    hJ, ← Set.ncard_union_eq (disjoint_neighborSet.mpr hdis v), ← neighborSet_sup,
    sdiff_sup_self, sup_of_le_left hd, ncard_neighborSet]

end VTHam.Join
