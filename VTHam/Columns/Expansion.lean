import VTHam.Orbit.Chain
import VTHam.Records.Trace

/-!
Expand a walk of links and turns into the labelled inputs used by
the last draw. Ownership is assigned to the unordered link, so
disjointness survives reversing a walk.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Columns
open Orbit Records

variable {X C V W : Type*} {S : Orbit.System X C} {A : Links S}
    {N : Network V W} {v : X → V} {l u : ℕ} {live : W → Bool}

structure Expansion (A : Links S) (N : Network V W) (v : X → V)
    (live : W → Bool) (l u : ℕ) where
  owner : W → Set X
  link : ∀ x, ∃ n U, N.Trace (fun _ _ ↦ False) (v x) (v (A.D x)) n 0 U ∧
    (∀ i ∈ U, live i = true ∧ owner i = A.key x) ∧
    l ≤ U.ncard ∧ U.ncard ≤ u ∧ n ≤ 2*U.ncard
  turn : ∀ w x, N.fixed.Adj (v (A.D x)) (v (S.step w x))

namespace Expansion
variable (B : Expansion A N v live l u)

theorem expand [Finite W] {x y : X} {r t : ℕ} {T : Set (Set X)}
    (h : A.Chain x y r t T) :
    ∃ n U, N.Trace (fun _ _ ↦ False) (v x) (v y) n 0 U ∧
      (∀ i ∈ U, live i = true ∧ B.owner i ∈ T) ∧
      r*l ≤ U.ncard ∧ U.ncard ≤ r*u ∧ n ≤ 2*U.ncard + t := by
  induction h with
  | nil => exact ⟨_,_,.nil _,by simp⟩
  | link x =>
    obtain ⟨n,U,p,h,lo,hi,cost⟩ := B.link x
    refine ⟨n,U,p,fun i hi ↦ ⟨(h i hi).1,(h i hi).2⟩,?_⟩
    simpa only [one_mul,Nat.add_zero] using And.intro lo (And.intro hi cost)
  | turn w x => exact ⟨_,_,.plain (B.turn w x),by simp⟩
  | rev _ ih =>
    obtain ⟨n,U,p,h⟩ := ih
    exact ⟨n,U,p.reverse (fun {_ _} h ↦ h.elim),h⟩
  | enlarge _ sub ih =>
    obtain ⟨n,U,p,h,e⟩ := ih
    exact ⟨n,U,p,fun i hi ↦ ⟨(h i hi).1, sub (h i hi).2⟩,e⟩
  | @join x y z r t a b T T' _ _ dis ih ih' =>
    obtain ⟨n,U,p,h,lo,hi,cost⟩ := ih
    obtain ⟨m,U',q,h',lo',hi',cost'⟩ := ih'
    have d : Disjoint U U' := Set.disjoint_left.mpr
      (fun i e f ↦ Set.disjoint_left.mp dis (h i e).2 (h' i f).2)
    refine ⟨n+m,U ∪ U',p.append q d,?_,?_⟩
    · rintro i (hi|hi)
      · exact ⟨(h i hi).1,.inl (h i hi).2⟩
      · exact ⟨(h' i hi).1,.inr (h' i hi).2⟩
    · rw [Set.ncard_union_eq d, Nat.add_mul, Nat.add_mul]
      omega

end Expansion
end VTHam.Columns
