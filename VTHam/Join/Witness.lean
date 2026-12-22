import VTHam.Join.Tables
import VTHam.Join.Alternating
import VTHam.Target.Lifts
import VTHam.Target.Corollaries

/-!
# Input to the final joining step

A witness uses the two original tables and the original short gate cycles.
Gate choices, flipped edges, switch states and the final cycle are outputs.
The vertex type may already be the bipartite double cover.
-/

noncomputable section

namespace VTHam.Join

open SimpleGraph Chvatal Chvatal.Access Target
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
    {G P : SimpleGraph V} {X S : Finset V}

structure Witness (G : SimpleGraph V) (X S : Finset V) (P : SimpleGraph V) where
  I : Type
  r : I → V
  E : Set V
  M : Prepared G r E
  A : SimpleGraph V
  B : SimpleGraph V
  C : SimpleGraph V
  tables : Tables M X S P A B C
  K : Type
  finiteK : Finite K
  gates : K → SimpleGraph V
  pairs : K → SimpleGraph V
  cycles : ∀ a, (gates a).IsCycles
  real : ∀ a, gates a ≤ G
  off : ∀ a, Disjoint (gates a).support (↑S : Set V)
  sep : Separated gates
  sub : ∀ a, pairs a ≤ gates a
  matching : ∀ a x, x ∈ (gates a).support → (pairs a).degree x = 1
  used : ∀ a, pairs a ≤ (A \ C) ⊔ B
  once : ∀ a, SparseCuts (A \ C) (pairs a)
  isolated : ∀ a ⦃x y⦄, (gates a).Adj x y → ¬(pairs a).Adj x y →
    x ∈ B.support → y ∉ B.support
  ordinary : SimpleGraph V
  free : Set V
  routes : FreeRoutes B pairs free
  part : ordinary ≤ B
  ordinaryMatching : ∀ v, (ordinary.neighborSet v).ncard ≤ 1
  freeEnd : ∀ ⦃x y⦄, ordinary.Adj x y → x ∈ free ∨ y ∈ free
  q : ℕ
  k : ℕ
  margin : 2*q^2 + 2 < k
  large : ∀ v ∈ B.support, k^2 ≤ (onCycle B ordinary v).ncard
  small : ∀ a, (gates a).support.ncard ≤ q
  short : ∀ p, {a | visits (A \ C) pairs a p}.ncard ≤ k

theorem Witness.complete (w : Witness G X S P) (hs : Supports S P) :
    ∃ F, Completion G X S P F := by
  let _ := w.finiteK
  have hsub : w.A \ w.C ≤ w.A := fun _ _ e => e.1
  have hf := GateFamily.of_cycles w.gates w.pairs
    (Disjoint.mono_left (support_mono hsub) w.tables.apart)
    w.cycles w.sep w.sub w.matching w.used w.once w.isolated
  refine w.tables.complete_of_ordinary hs hf ?_ ?_ w.routes w.part w.ordinaryMatching
    w.freeEnd w.margin w.large ?_ w.short
  · exact fun a _ _ e => w.real a e.1
  · exact fun a => (w.off a).mono_left (support_mono (w.sub a))
  · exact fun a => (Set.ncard_le_ncard (support_mono (w.sub a))).trans (w.small a)

/-- Both ambient types feed the same graph-theoretic proof. The set of
unselected copies in the second branch is allowed to be arbitrarily large. -/
inductive Built (G : SimpleGraph V) (X S : Finset V) (P : SimpleGraph V) : Prop
  | direct (w : Witness G X S P)
  | double (b : V → Bool) (w : Witness G.bipartiteDoubleCover (liftDeleted (pickSide b) X)
      (S.map (pickSide b)) (P.map (pickSide b)))

theorem Built.complete (h : Built G X S P) (hs : Supports S P) :
    ∃ F, Completion G X S P F := by
  cases h with
  | direct w => exact w.complete hs
  | double b w =>
    obtain ⟨F,hF⟩ := w.complete (hs.lift _)
    exact ⟨_,hF.project_double b⟩

/-- The remaining construction obligation involves only normalized
matchings. Constants are uniform in the graph and the prescribed sets. -/
theorem theoremB_of_tables (c d₀ : ℕ) (hc : 0 < c)
    (build : ∀ (U : Type) [Fintype U] [DecidableEq U] (H : SimpleGraph U) (d : ℕ),
      H.Connected → (∀ u v : U, ∃ f : H ≃g H, f u = v) →
      (∀ v, H.degree v = d) → d₀ ≤ d →
      ∀ (X S : Finset U) (M : SimpleGraph U),
      Disjoint X S → c * (X.card + S.card) ≤ d →
      Matching S M → Balanced H X M → Marked H X M → Built H X S M) :
    TheoremB := by
  apply theoremB_of_matchingCase
  refine ⟨c,d₀,hc,?_⟩
  intro U _ _ H d hconn ht hreg hd X S M hdis hsize hm hb he
  exact (build U H d hconn ht hreg hd X S M hdis hsize hm hb he).complete hm.supported

end VTHam.Join
