import VTHam.Columns.Mate
import VTHam.Columns.Expansion

/-!
A run of straight steps has exactly d labelled inputs. At most three
fixed edges are needed between successive runs and at either end.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Columns
open Records

variable {X P W V : Type*} {A : Ports P X} {N : Network V W}
  {v : X → V} {live : W → Bool} {d : ℕ}

/-- A fixed connection in the compressed graph. -/
def Short (N : Network V W) (x y : V) : Prop :=
  ∃ n ≤ 3, N.Trace (fun _ _ ↦ False) x y n 0 ∅

lemma Short.rev {x y} (e : Short N x y) : Short N y x := by
  obtain ⟨n,hn,h⟩ := e
  exact ⟨n,hn,h.reverse fun {_ _} h ↦ h.elim⟩

/-- Labels not used in the chosen straight matchings need no owner. -/
structure Rails (A : Ports P X) (N : Network V W) (v : X → V)
    (live : W → Bool) (d : ℕ) where
  port : P → V
  slot : W → Option P
  pieces : ∀ p, ∃ U, N.Trace (fun _ _ ↦ False) (port p) (port (A.rail p)) d 0 U ∧
    U.ncard = d ∧ ∀ i ∈ U, live i = true ∧ (slot i = some p ∨ slot i = some (A.rail p))
  term : ∀ x, Short N (v x) (port (A.enter x))
  gap : ∀ p q, A.turn p = .inr q → Short N (port p) (port q)

namespace Rails
variable (B : Rails A N v live d) {p q : P} {i : W}

def owns (p : P) (i : W) := B.slot i = some p ∨ B.slot i = some (A.rail p)

theorem owns.same (hp : B.owns p i) (hq : B.owns q i) : q = p ∨ q = A.rail p := by
  rcases hp with e|e <;> rcases hq with f|f
  · exact .inl (Option.some.inj (f.symm.trans e))
  · have h := Option.some.inj (f.symm.trans e)
    exact .inr ((A.rail_back q).symm.trans (congrArg A.rail h))
  · exact .inr (Option.some.inj (f.symm.trans e))
  · exact .inl (A.rail_back.injective (Option.some.inj (f.symm.trans e)))

def later (p : P) (i : W) :=
  ∃ q, A.rank p ≤ A.rank q ∧ A.finish p = A.finish q ∧ B.owns q i

theorem disjoint {U S : Set W} (e : A.Step p q)
    (here : ∀ i ∈ U, B.owns p i) (rest : ∀ i ∈ S, B.later q i) : Disjoint U S := by
  refine Set.disjoint_left.mpr ?_
  intro i h g
  obtain ⟨r,le,eq,f⟩ := rest i g
  rcases owns.same B (here i h) f with rfl|rfl
  · exact (e.lt.trans_le le).false
  · exact A.opposite p (e.same.trans eq)

theorem run [Finite W] (big : 6 ≤ d) {x : X}
    (path : A.Path p q) (ex : A.turn (A.rail q) = .inl x) :
    ∃ n U, N.Trace (fun _ _ ↦ False) (B.port p) (v x) n 0 U ∧
      (∀ i ∈ U, live i = true ∧ B.later p i) ∧
      d ≤ U.ncard ∧ U.ncard ≤ (A.cap-A.rank p)*d ∧ n+3 ≤ 2*U.ncard := by
  induction path with
  | stay p =>
    obtain ⟨U,t,h,hu⟩ := B.pieces p
    obtain ⟨m,hm,e⟩ := (B.term x).rev
    rw [A.terminal ex] at e
    have trace := t.append e (Set.disjoint_empty _)
    rw [Set.union_empty] at trace
    refine ⟨_,_,trace,?_,h.ge,?_,by omega⟩
    · exact fun i hi ↦ ⟨(hu i hi).1,p,le_rfl,rfl,(hu i hi).2⟩
    · rw [h]
      have := A.bound p
      exact Nat.le_mul_of_pos_left _ (by omega)
  | @push p q r e _ ih =>
    obtain ⟨n,U,t,h,hu,hi,cost⟩ := ih ex
    obtain ⟨Y,y,hy,slots⟩ := B.pieces p
    obtain ⟨m,hm,gap⟩ := B.gap _ _ e
    have dis := B.disjoint (U := Y) (S := U) e (fun i hi ↦ (slots i hi).2)
      (fun i hi ↦ (h i hi).2)
    have left := y.append gap (Set.disjoint_empty _)
    rw [Set.union_empty] at left
    refine ⟨_,_,left.append t dis,?_,?_⟩
    · rintro i (hi|hi)
      · exact ⟨(slots i hi).1,p,le_rfl,rfl,(slots i hi).2⟩
      · obtain ⟨live',s,le,eq,f⟩ := h i hi
        exact ⟨live',s,e.lt.le.trans le,e.same.trans eq,f⟩
    · rw [Set.ncard_union_eq dis,hy]
      have lt := e.lt
      have cap := A.bound q
      have room := Nat.mul_le_mul_right d
        (show A.cap - A.rank q + 1 ≤ A.cap - A.rank p by omega)
      rw [Nat.succ_mul] at room
      omega

theorem full [Finite W] (big : 6 ≤ d) (x : X) :
    ∃ n U, N.Trace (fun _ _ ↦ False) (v x) (v (A.mate x)) n 0 U ∧
      (∀ i ∈ U, live i = true ∧ B.later (A.enter x) i) ∧
      d ≤ U.ncard ∧ U.ncard ≤ A.cap*d ∧ n ≤ 2*U.ncard := by
  have ex : A.turn (A.rail (A.rail (A.enter (A.mate x)))) = .inl (A.mate x) := by
    rw [A.rail_back,A.start]
  obtain ⟨n,U,t,h,lo,hi,cost⟩ := B.run big (A.route x) ex
  obtain ⟨m,hm,e⟩ := B.term x
  have trace := e.append t (Set.empty_disjoint _)
  rw [Set.empty_union] at trace
  exact ⟨_,_,trace,h,lo,hi.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),by omega⟩

end Rails
end VTHam.Columns
