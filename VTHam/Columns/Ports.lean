import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Basic

/-!
Suppress each run of straight steps to a pair of ports. At a port one
may exit to a short cycle, continue to another run, or turn through the
return matching at column zero. Ranks increase on continuation.
-/
noncomputable section
open scoped Classical

namespace VTHam.Columns

/-- P indexes the two ends of each run of straight steps. X indexes the
endpoints on the ordinary cycles and on the A-pairs if present. -/
structure Ports (P X : Type*) where
  rail : P → P
  rail_back : Function.Involutive rail
  rail_free : ∀ p, rail p ≠ p
  enter : X → P
  turn : P → X ⊕ P
  start : ∀ x, turn (enter x) = .inl x
  terminal : ∀ {p x}, turn p = .inl x → enter x = p
  across : ∀ {p q}, turn p = .inr q → turn q = .inr p
  different : ∀ {p q}, turn p = .inr q → p ≠ q
  rank : P → ℕ
  cap : ℕ
  bound : ∀ p, rank p < cap
  rise : ∀ {p q}, turn (rail p) = .inr q → rank p < rank q

namespace Ports
variable {P X : Type*} (A : Ports P X)

def Step (p q : P) := A.turn (A.rail p) = .inr q

inductive Path : P → P → Prop where
  | stay (p : P) : Path p p
  | push {p q r} : A.Step p q → Path q r → Path p r

variable {A} {p q r s : P} {x y : X}

lemma Step.lt (e : A.Step p q) : A.rank p < A.rank q := A.rise e

lemma Step.unique (e : A.Step p q) (f : A.Step p r) : q = r :=
  Sum.inr.inj ((Eq.symm e).trans f)

lemma Step.reverse (e : A.Step p q) : A.Step (A.rail q) (A.rail p) := by
  unfold Step
  rw [A.rail_back]
  exact A.across e

lemma Step.prev (e : A.Step p q) (f : A.Step r q) : p = r :=
  A.rail_back.injective (e.reverse.unique f.reverse)

lemma Path.le (p : A.Path q r) : A.rank q ≤ A.rank r := by
  induction p with
  | stay => exact le_rfl
  | push e _ ih => exact e.lt.le.trans ih

lemma Path.trans (a : A.Path p q) (b : A.Path q r) : A.Path p r := by
  induction a with
  | stay => exact b
  | push e _ ih => exact .push e (ih b)

lemma Path.reverse (a : A.Path p q) : A.Path (A.rail q) (A.rail p) := by
  induction a with
  | stay => exact .stay _
  | push e _ ih => exact ih.trans (.push e.reverse (.stay _))

lemma Path.last (a : A.Path p q) : p = q ∨ ∃ r, A.Path p r ∧ A.Step r q := by
  induction a with
  | stay => exact .inl rfl
  | @push p q r e _ ih =>
    rcases ih with rfl | ⟨t,h,g⟩
    · exact .inr ⟨p,.stay _,e⟩
    · exact .inr ⟨t,.push e h,g⟩

/-- No path goes back through the same run in reverse. -/
theorem no_reverse (A : Ports P X) (p) : ¬ A.Path p (A.rail p) := by
  suffices main : ∀ n p, A.cap - A.rank p = n → ¬A.Path p (A.rail p) from main _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn path
    have first (q) (e : A.Step p q) (tail : A.Path q (A.rail p)) : False := by
      rcases tail.last with endp|⟨r,h,g⟩
      · exact A.different e endp.symm
      · have eq := g.prev e.reverse
        subst r
        have lt := e.lt
        have up := A.bound q
        exact ih (A.cap - A.rank q) (by omega) q rfl h
    generalize he : A.rail p = z at path first
    cases path with
    | stay => exact A.rail_free _ he
    | push e tail => exact first _ e tail

theorem find_end (A : Ports P X) (p : P) :
    ∃ x, A.Path p (A.rail (A.enter x)) := by
  suffices main : ∀ n p, A.cap - A.rank p = n →
      ∃ x, A.Path p (A.rail (A.enter x)) from main _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn
    cases he : A.turn (A.rail p) with
    | inl x =>
      refine ⟨x,?_⟩
      rw [A.terminal he,A.rail_back]
      exact .stay _
    | inr q =>
      have lt := A.rise he
      have up := A.bound q
      obtain ⟨x,h⟩ := ih (A.cap - A.rank q) (by omega) q rfl
      exact ⟨x,.push he h⟩

lemma start_inj (A : Ports P X) : Function.Injective A.enter := by
  intro x y eq
  have h := A.start x
  rw [eq,A.start] at h
  exact (Sum.inl.inj h).symm

end Ports
end VTHam.Columns
