import VTHam.Columns.Sweep
import VTHam.Columns.Boundary

/-!
A sequence of perfect matchings between consecutive columns determines
the entire straight part of a table, including the pairing on the ports.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns.Sweep
open Records

variable {I V W P : Type*} {d : ℕ} {N : Network V W} {live : W → Bool}
    {p : P → V} {D : OrderData P} (S : Sweep I V d)

def endAt (a : S.Row × Bool) : V := S.pos a.1 (if a.2 then d else 0)

lemma end_inj : Function.Injective S.endAt := by
  rintro ⟨r,t⟩ ⟨s,u⟩ e
  have hd := S.size
  have h : (if t then d else 0) ≤ d := by split <;> omega
  have k : (if u then d else 0) ≤ d := by split <;> omega
  obtain ⟨eq,a⟩ := S.grid.unique (r := r) (s := s) h k e
  rw [eq]
  cases t <;> cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at a <;> first | rfl | omega

lemma end_range : Set.range S.endAt = S.boundary := by
  rw [← S.grid_boundary]
  ext x
  constructor
  · rintro ⟨⟨r,t⟩,rfl⟩
    cases t
    · exact ⟨r,.inl rfl⟩
    · exact ⟨r,.inr rfl⟩
  · rintro ⟨r,e|e⟩
    · exact ⟨(r,false),e.symm⟩
    · exact ⟨(r,true),e.symm⟩

def Ranks (D : OrderData P) (p : P → V) :=
  ∀ a i j, p i ∈ S.col a 0 → p j ∈ S.col a d → D.rank i + D.rank j + 1 = D.cap

lemma has_boundary (one : Function.Injective p) (range : Set.range p = S.boundary)
    (rank : S.Ranks D p) : Nonempty (Grid.Boundary S.grid D p) := by
  have eq := range.trans S.end_range.symm
  have all (x) : ∃ i, p i = S.endAt x := by
    change S.endAt x ∈ Set.range p
    rw [eq]
    exact Set.mem_range_self x
  choose f hf using all
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact S.end_inj ((hf x).symm.trans ((congrArg p h).trans (hf y)))
    · intro i
      obtain ⟨x,hx⟩ := (show p i ∈ Set.range S.endAt by rw [← eq]; exact Set.mem_range_self _)
      exact ⟨x,one ((hf x).trans hx)⟩
  let e := Equiv.ofBijective f bij
  have l (r) : p (e (r,false)) = S.pos r 0 := hf _
  have r (u) : p (e (u,true)) = S.pos u d := hf _
  refine ⟨⟨e,l,r,fun u ↦ rank u.1 _ _ ?_ ?_⟩⟩
  · rw [l]
    exact S.mem _ (Nat.zero_le _)
  · rw [r]
    exact S.mem _ le_rfl

theorem realize [Finite W] {G : SimpleGraph V}
    (one : Function.Injective p) (range : Set.range p = S.boundary)
    (rank : S.Ranks D p) (real : S.Follows G.Adj)
    (liveEdges : S.Follows fun x y ↦ ∃ w, N.Uses w x y ∧ live w = true) :
    ∃ J ≤ G, Nonempty (Straight D p N live d J S.area) := by
  obtain ⟨b⟩ := S.has_boundary one range rank
  refine ⟨S.grid.line,S.sub real,?_⟩
  rw [← S.grid_area]
  exact ⟨b.straight fun r _ hi ↦ S.follows liveEdges r hi⟩

end VTHam.Columns.Sweep
