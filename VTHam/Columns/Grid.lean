import VTHam.Columns.Segments

/-!
Rows are labelled at their first column. Consecutive bijections then
give labels in every other column. This file verifies the undirected
graph obtained by forgetting the row labels.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns
open Join.Cancel

variable {R V : Type*} {d : ℕ}

structure Grid (R V : Type*) (d : ℕ) where
  size : 2 ≤ d
  pos : R → ℕ → V
  unique : ∀ {r s : R} {i j : ℕ}, i ≤ d → j ≤ d →
    pos r i = pos s j → r = s ∧ i = j

namespace Grid
variable (g : Grid R V d)

def line : SimpleGraph V where
  Adj x y := ∃ r i j, i ≤ d ∧ j ≤ d ∧ (i+1 = j ∨ j+1 = i) ∧ x = g.pos r i ∧ y = g.pos r j
  symm := by
    constructor
    rintro _ _ ⟨r,i,j,hi,hj,h,a,b⟩
    exact ⟨r,j,i,hj,hi,h.symm,b,a⟩
  loopless := by
    constructor
    rintro x ⟨r,i,j,hi,hj,h,a,b⟩
    have := (g.unique hi hj (a.symm.trans b)).2
    omega

def area : Set V := {x | ∃ r i, i ≤ d ∧ x = g.pos r i}
def tips : Set V := {x | ∃ r, x = g.pos r 0 ∨ x = g.pos r d}

lemma subset : g.tips ⊆ g.area := by
  rintro x ⟨r,e|e⟩
  · exact ⟨r,0,Nat.zero_le _,e⟩
  · exact ⟨r,d,le_rfl,e⟩

lemma step (r) {i : ℕ} (hi : i < d) : g.line.Adj (g.pos r i) (g.pos r (i+1)) :=
  ⟨r,i,i+1,hi.le,hi,.inl rfl,rfl,rfl⟩

lemma adj {r i y} (hi : i ≤ d) (e : g.line.Adj (g.pos r i) y) :
    ∃ j ≤ d, (i+1 = j ∨ j+1 = i) ∧ y = g.pos r j := by
  obtain ⟨s,l,j,hl,hj,h,a,b⟩ := e
  obtain ⟨rfl,rfl⟩ := g.unique hi hl a
  exact ⟨j,hj,h,b⟩

lemma ends {r i} (hi : i ≤ d) : g.pos r i ∈ g.tips ↔ i = 0 ∨ i = d := by
  constructor
  · rintro ⟨s,e|e⟩
    · exact .inl (g.unique hi (Nat.zero_le _) e).2
    · exact .inr (g.unique hi le_rfl e).2
  · rintro (rfl|rfl)
    · exact ⟨r,.inl rfl⟩
    · exact ⟨r,.inr rfl⟩

lemma independent {x y} (hx : x ∈ g.tips) (hy : y ∈ g.tips) : ¬g.line.Adj x y := by
  rintro ⟨r,i,j,hi,hj,h,rfl,rfl⟩
  have := g.size
  have l := (g.ends hi).mp hx
  have r' := (g.ends hj).mp hy
  omega

lemma reachable (r) {i : ℕ} (hi : i ≤ d) : g.line.Reachable (g.pos r 0) (g.pos r i) := by
  induction i with
  | zero => exact .rfl
  | succ i ih => exact (ih (by omega)).trans (g.step r hi).reachable

lemma first (r) : g.line.neighborSet (g.pos r 0) = {g.pos r 1} := by
  ext y
  constructor
  · intro h
    obtain ⟨j,_,e,rfl⟩ := g.adj (Nat.zero_le _) h
    rw [show j = 1 by omega]
    exact rfl
  · rintro rfl
    exact g.step r ((show 0 < 2 by decide).trans_le g.size)

lemma last (r) : g.line.neighborSet (g.pos r d) = {g.pos r (d-1)} := by
  have := g.size
  ext y
  constructor
  · intro h
    obtain ⟨j,_,e,rfl⟩ := g.adj le_rfl h
    rw [show j = d-1 by omega]
    exact rfl
  · rintro rfl
    exact ⟨r,d,d-1,le_rfl,by omega,.inr (by omega),rfl,rfl⟩

lemma middle (r) {i : ℕ} (h : 0 < i) (l : i < d) :
    g.line.neighborSet (g.pos r i) = {g.pos r (i-1),g.pos r (i+1)} := by
  ext y
  constructor
  · intro a
    obtain ⟨j,_,e,rfl⟩ := g.adj l.le a
    rcases e with rfl|e
    · exact .inr rfl
    · rw [show j = i-1 by omega]
      exact .inl rfl
  · rintro (rfl|rfl)
    · exact ⟨r,i,i-1,l.le,by omega,.inr (by omega),rfl,rfl⟩
    · exact g.step r l

theorem segments : Segments g.line g.area g.tips := by
  refine ⟨⟨g.subset,?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ g.area
    · rw [mass, mass, ite_eq_left hx]
      obtain ⟨r,i,hi,rfl⟩ := hx
      by_cases he : g.pos r i ∈ g.tips
      · rw [ite_eq_left he]
        rcases (g.ends hi).mp he with rfl|rfl
        · rw [valency, g.first, Set.ncard_singleton]
          norm_num
        · rw [valency, g.last, Set.ncard_singleton]
          norm_num
      · rw [ite_eq_right he]
        have e := mt (g.ends hi).mpr he
        have ne : g.pos r (i-1) ≠ g.pos r (i+1) :=
          fun eq ↦ by have := (g.unique (by omega) (by omega) eq).2; omega
        rw [valency, g.middle r (by omega) (by omega), Set.ncard_pair ne]
        norm_num
    · have no : x ∉ g.tips := fun h ↦ hx (g.subset h)
      have nil : g.line.neighborSet x = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro _ ⟨r,i,j,hi,_,_,e,_⟩
        exact hx ⟨r,i,hi,e⟩
      simp [mass,valency,hx,no,nil]
  · rintro _ ⟨r,i,hi,rfl⟩
    exact ⟨_,⟨r,.inl rfl⟩,(g.reachable r hi).symm⟩

end Grid
end VTHam.Columns
