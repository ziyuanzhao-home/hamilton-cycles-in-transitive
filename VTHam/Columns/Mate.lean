import VTHam.Columns.Ports

/-!
The terminal pairing. Following the unique direction along each
rail has a unique endpoint. The two orientations of a rail always
lead to different endpoints, interchanged by the same involution.
-/
noncomputable section
open scoped Classical

namespace VTHam.Columns.Ports

variable {P X : Type*} {A : Ports P X} {p q r : P} {x y : X}

lemma Path.compare (a : A.Path p q) (b : A.Path p r) :
    A.Path q r ∨ A.Path r q := by
  induction a with
  | stay => exact .inl b
  | @push p s q e tail ih =>
    cases b with
    | stay => exact .inr (.push e tail)
    | push f g =>
      obtain rfl := e.unique f
      exact ih g

lemma final_unique (a : A.Path (A.rail (A.enter x)) (A.rail (A.enter y))) : x = y := by
  have h : A.rail (A.enter x) = A.rail (A.enter y) := by
    suffices aux : ∀ r, A.Path (A.rail (A.enter x)) r → A.rail (A.enter x) = r from aux _ a
    intro r path
    cases path with
    | stay => rfl
    | push e _ =>
      unfold Step at e
      rw [A.rail_back,A.start] at e
      contradiction
  exact A.start_inj (A.rail_back.injective h)

variable (A)

def finish (p) := (A.find_end p).choose

theorem to_end (p) : A.Path p (A.rail (A.enter (A.finish p))) := (A.find_end p).choose_spec

def mate (x) := A.finish (A.enter x)

theorem route (x) : A.Path (A.enter x) (A.rail (A.enter (A.mate x))) := A.to_end _

variable {A}
lemma Path.finish_eq (h : A.Path p (A.rail (A.enter x))) : A.finish p = x :=
  ((A.to_end p).compare h).elim final_unique (fun e ↦ (final_unique e).symm)

lemma Path.same (h : A.Path p q) : A.finish p = A.finish q :=
  (h.trans (A.to_end q)).finish_eq

lemma Step.same (e : A.Step p q) : A.finish p = A.finish q :=
  (Path.push e (.stay q)).same

lemma exits (e : A.turn (A.rail p) = .inl x) : A.finish p = x := by
  have h : A.Path p (A.rail (A.enter x)) := by
    rw [A.terminal e,A.rail_back]
    exact .stay _
  exact h.finish_eq

variable (A)

theorem flip_end (p : P) : A.mate (A.finish p) = A.finish (A.rail p) := by
  have h := (A.to_end p).reverse
  rw [A.rail_back] at h
  exact h.same

theorem finish_start (x) : A.finish (A.rail (A.enter x)) = x :=
  Path.finish_eq (.stay _)

theorem mate_back : Function.Involutive A.mate := by
  intro x
  exact (A.flip_end (A.enter x)).trans (A.finish_start x)

theorem mate_free (x) : A.mate x ≠ x := by
  intro h
  have p := A.route x
  rw [h] at p
  exact A.no_reverse _ p

theorem opposite (p : P) : A.finish p ≠ A.finish (A.rail p) := by
  rw [← A.flip_end]
  exact (A.mate_free _).symm

end VTHam.Columns.Ports
