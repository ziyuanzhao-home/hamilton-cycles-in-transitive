import VTHam.Join.Gates

/-! # Unions of disjoint gate matchings -/

noncomputable section

namespace VTHam.Join

open SimpleGraph
open scoped Classical

variable {V K : Type*} {A B : SimpleGraph V}

/-- Take the edges of the gates in U and no other edges. -/
def bundle (H : K → SimpleGraph V) (U : Set K) : SimpleGraph V where
  Adj x y := ∃ a ∈ U, (H a).Adj x y
  symm := ⟨fun _ _ ⟨a,h,e⟩ => ⟨a,h,e.symm⟩⟩
  loopless := ⟨fun _ ⟨_,_,e⟩ => e.ne rfl⟩

def Separated (H : K → SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, a ≠ b → Disjoint (H a).support (H b).support

/-- A gate visits a path when it has a default pair on it. Components of A
without edges never count as visits, even if their vertices lie on B. -/
def visits (A : SimpleGraph V) (H : K → SimpleGraph V) (a : K)
    (p : A.ConnectedComponent) : Prop :=
  ∃ x y, x ∈ p.supp ∧ A.Adj x y ∧ (H a).Adj x y

lemma bundle_sparse {H : K → SimpleGraph V} {U : Set K}
    (once : ∀ a, SparseCuts A (H a))
    (unique : ∀ a ∈ U, ∀ b ∈ U, ∀ p, visits A H a p → visits A H b p → a = b) :
    SparseCuts A (bundle H U) := by
  rintro x y z w hxy ⟨a,ha,axy⟩ hzw ⟨b,hb,bzw⟩ h
  have heq := unique a ha b hb (A.connectedComponentMk x)
    ⟨x,y,rfl,hxy,axy⟩ ⟨z,w,ConnectedComponent.sound h.symm,hzw,bzw⟩
  subst b
  exact once a hxy axy hzw bzw h

variable [Fintype V] {H L : K → SimpleGraph V}

lemma visits_bound (A : SimpleGraph V) (H : K → SimpleGraph V) (a : K) :
    {p | visits A H a p}.ncard ≤ (H a).support.ncard := by
  refine (Set.ncard_le_ncard (t := A.connectedComponentMk '' (H a).support) ?_).trans
    Set.ncard_image_le
  rintro p ⟨x,y,hx,_,e⟩
  exact ⟨x,e.left_mem_support,hx⟩

lemma bundle_degree_at (sep : Separated H) {U : Set K} {a : K} (ha : a ∈ U)
    {v : V} (hv : v ∈ (H a).support) :
    (bundle H U).degree v = (H a).degree v := by
  have hn : (bundle H U).neighborSet v = (H a).neighborSet v := by
    ext w
    rw [mem_neighborSet, mem_neighborSet]
    constructor
    · rintro ⟨b,_,e⟩
      have he : a = b := by
        by_contra hn
        exact Set.disjoint_left.mp (sep hn) hv e.left_mem_support
      exact he.symm ▸ e
    · exact fun e => ⟨a,ha,e⟩
  rw [← ncard_neighborSet, ← ncard_neighborSet, hn]

lemma bundle_degree_eq (sep : Separated H) (hs : ∀ a, (H a).support = (L a).support)
    (hd : ∀ a v, (H a).degree v = (L a).degree v) (U : Set K) (v : V) :
    (bundle H U).degree v = (bundle L U).degree v := by
  have sep' : Separated L := fun {a b} hn => by rw [← hs, ← hs]; exact sep hn
  by_cases h : ∃ a ∈ U, v ∈ (H a).support
  · obtain ⟨a,ha,hv⟩ := h
    have hv' : v ∈ (L a).support := hs a ▸ hv
    rw [bundle_degree_at sep ha hv, bundle_degree_at sep' ha hv', hd]
  · have h0 : (bundle H U).degree v = 0 := by
      rw [degree_eq_zero]
      rintro _ ⟨a,ha,e⟩
      exact h ⟨a,ha,e.left_mem_support⟩
    have h1 : (bundle L U).degree v = 0 := by
      rw [degree_eq_zero]
      rintro _ ⟨a,ha,e⟩
      exact h ⟨a,ha,by rw [hs]; exact e.left_mem_support⟩
    rw [h0,h1]

/-- Gate data verified one gate at a time. The last two conditions say that
no flipped edge joins two B vertices and each A path sees a gate at most once. -/
structure GateFamily (A B : SimpleGraph V) (H L : K → SimpleGraph V) : Prop where
  separate : Separated H
  defaults : ∀ a, H a ≤ A ⊔ B
  fresh : ∀ a, Disjoint ((A ⊔ B) \ H a) (L a)
  common : ∀ a, (H a).support = (L a).support
  matchingOld : ∀ a v, (H a).degree v ≤ 1
  matchingNew : ∀ a v, (L a).degree v ≤ 1
  isolated : ∀ a ⦃x y⦄, (L a).Adj x y → x ∈ B.support → y ∉ B.support
  once : ∀ a, SparseCuts A (H a)

lemma GateFamily.degree_eq (h : GateFamily A B H L) (a : K) (v : V) :
    (H a).degree v = (L a).degree v := by
  have hiff : 0 < (H a).degree v ↔ 0 < (L a).degree v := by
    rw [degree_pos_iff_mem_support, degree_pos_iff_mem_support, h.common]
  have := h.matchingOld a v
  have := h.matchingNew a v
  omega

lemma GateFamily.intoFirst (h : GateFamily A B H L) (U : Set K) :
    IntoFirst A B (bundle H U) (bundle L U) := by
  rintro x y he ⟨a,ha,ex⟩
  have hx : x ∈ (L a).support := h.common a ▸ ex.left_mem_support
  obtain ⟨w,hw⟩ := (L a).mem_support.mp hx
  have hn := h.isolated a hw he.left_mem_support
  have hw' : w ∈ (H a).support := (h.common a).symm ▸ hw.right_mem_support
  obtain ⟨z,hz⟩ := (H a).mem_support.mp hw'
  have hA : A.Adj w z := (show A.Adj w z ∨ B.Adj w z from h.defaults a hz).resolve_right
    (fun e => hn e.left_mem_support)
  exact ⟨w,hA.left_mem_support,a,ha,hw⟩

lemma GateFamily.opened_degree [DecidableEq V] (h : GateFamily A B H L)
    (U : Set K) (v : V) :
    (opened A B (bundle H U) (bundle L U)).degree v = (A ⊔ B).degree v := by
  apply Join.opened_degree
  · rintro x y ⟨a,_,e⟩
    exact h.defaults a e
  · apply SimpleGraph.disjoint_left.mpr
    rintro x y he ⟨a,ha,f⟩
    exact SimpleGraph.disjoint_left.mp (h.fresh a) x y
      ⟨he.1,fun e => he.2 ⟨a,ha,e⟩⟩ f
  · exact fun w => (bundle_degree_eq h.separate h.common h.degree_eq U w).symm

end VTHam.Join
