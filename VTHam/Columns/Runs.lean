import VTHam.Columns.Rails
import VTHam.Columns.Turns

/-!
The expansion estimates for complete links. The owner of a labelled
edge is the unordered pair of terminals reached in the two directions
along its straight run.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Columns.Rails
open Orbit Records

variable {X C V W P : Type*} {A : Ports P X} {N : Network V W}
  {v : X → V} {live : W → Bool} {d : ℕ}
  (B : Rails A N v live d) (F : Turns X C)

def owner (i : W) : Set X :=
  match B.slot i with
  | none => ∅
  | some p => {A.finish p, A.mate (A.finish p)}

lemma owner_eq {p i} (h : B.owns p i) :
    B.owner i = {A.finish p,A.mate (A.finish p)} := by
  unfold owner
  rcases h with e|e
  · rw [e]
  · rw [e]
    change {A.finish (A.rail p), A.mate (A.finish (A.rail p))} = _
    rw [← A.flip_end,A.mate_back,Set.pair_comm]

lemma of_later {i x} (h : B.later (A.enter x) i) :
    B.owner i = (F.links A).key x := by
  obtain ⟨p,_,eq,hp⟩ := h
  rw [B.owner_eq hp, ← eq]
  change {A.mate x,A.mate (A.mate x)} = {x,A.mate x}
  rw [A.mate_back,Set.pair_comm]

def expansion [Finite W] (big : 6 ≤ d) (fixed : ∀ w x, N.fixed.Adj (v x) (v (F.F w x))) :
    Expansion (F.links A) N v live d (A.cap*d) where
  owner := B.owner
  turn w x := fixed w (A.mate x)
  link x := by
    obtain ⟨n,U,p,h,rest⟩ := B.full big x
    exact ⟨n,U,p,fun i hi ↦ ⟨(h i hi).1,B.of_later F (h i hi).2⟩,rest⟩

end VTHam.Columns.Rails
