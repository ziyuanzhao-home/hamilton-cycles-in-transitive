import VTHam.Columns.Grid
import VTHam.Columns.Straight

/-!
A surviving labelled input for every horizontal edge suffices. Its
two ends determine a unique row and step, even if a second input
could have supplied the same edge.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns.Grid
open Records

variable {V R W P : Type*} {d : ℕ} {g : Grid R V d}
    {N : Network V W} {live : W → Bool}

def Labelled (g : Grid R V d) (N : Network V W) (live : W → Bool) :=
  ∀ r i, i < d → ∃ w, N.Uses w (g.pos r i) (g.pos r (i+1)) ∧ live w = true

def Uses (g : Grid R V d) (N : Network V W) (w : W) (r : R) (i : ℕ) :=
  i < d ∧ N.Uses w (g.pos r i) (g.pos r (i+1))

lemma Uses.unique {w r s i j} (h : g.Uses N w r i) (k : g.Uses N w s j) :
    r = s ∧ i = j := by
  obtain ⟨hi,a⟩ := h
  obtain ⟨hj,b⟩ := k
  have eq : (g.pos r i = g.pos s j) ∨
      (g.pos r i = g.pos s (j+1) ∧ g.pos r (i+1) = g.pos s j) := by
    rcases a with ⟨a,c⟩|⟨a,c⟩ <;> rcases b with ⟨b,e⟩|⟨b,e⟩
    · exact .inl (a.trans b.symm)
    · exact .inr ⟨a.trans e.symm,c.trans b.symm⟩
    · exact .inr ⟨a.trans e.symm,c.trans b.symm⟩
    · exact .inl (a.trans b.symm)
  rcases eq with e|⟨e,f⟩
  · exact g.unique hi.le hj.le e
  · have := (g.unique hi.le hj e).2
    have := (g.unique hi hj.le f).2
    omega

def owns (g : Grid R V d) (N : Network V W) (w : W) (r : R) : Prop :=
  ∃ i, g.Uses N w r i

def slot (g : Grid R V d) (N : Network V W) (f : R → P) (w : W) : Option P :=
  if h : ∃ r, g.owns N w r then some (f h.choose) else none

lemma Uses.position {w r i} (h : g.Uses N w r i) (f : R → P) :
    g.slot N f w = some (f r) := by
  have ok : ∃ s, g.owns N w s := ⟨r,i,h⟩
  rw [slot,dite_eq_left ok]
  obtain ⟨j,e⟩ := ok.choose_spec
  rw [(e.unique h).1]

lemma Labelled.partialTrace [Finite W] (h : g.Labelled N live) (r : R) {n : ℕ} (hn : n ≤ d) :
    ∃ T, N.Trace (fun _ _ ↦ False) (g.pos r n) (g.pos r 0) n 0 T ∧ T.ncard = n ∧
      ∀ w ∈ T, live w = true ∧ ∃ i < n, g.Uses N w r i := by
  induction n with
  | zero => exact ⟨∅,.nil _,Set.ncard_empty _,by simp⟩
  | succ n ih =>
    obtain ⟨T,t,size,own⟩ := ih (by omega)
    obtain ⟨w,u,b⟩ := h r n hn
    have use : g.Uses N w r n := ⟨hn,u⟩
    have fresh : w ∉ T := by
      intro hw
      obtain ⟨i,hi,e⟩ := (own w hw).2
      exact hi.ne (e.unique use).2
    refine ⟨insert w T,.mark w u.symm fresh t,by rw [Set.ncard_insert_of_notMem fresh,size],?_⟩
    rintro j (rfl|hj)
    · exact ⟨b,n,by omega,use⟩
    · obtain ⟨a,i,le,e⟩ := own j hj
      exact ⟨a,i,by omega,e⟩

lemma Labelled.full [Finite W] (h : g.Labelled N live) (r : R) (f : R → P) :
    ∃ T, N.Trace (fun _ _ ↦ False) (g.pos r 0) (g.pos r d) d 0 T ∧ T.ncard = d ∧
      ∀ w ∈ T, live w = true ∧ g.slot N f w = some (f r) := by
  obtain ⟨T,t,size,own⟩ := h.partialTrace r le_rfl
  refine ⟨T,t.reverse (by simp),size,?_⟩
  intro w hw
  obtain ⟨l,_,_,e⟩ := own w hw
  exact ⟨l,e.position f⟩

end VTHam.Columns.Grid
