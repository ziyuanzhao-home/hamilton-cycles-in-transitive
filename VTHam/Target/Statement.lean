import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Prescribed linear forests

Every auxiliary graph uses the original vertex type, with isolated vertices
outside its stated support. Only the final walk changes the vertex type.
-/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- Every edge has both endpoints in the prescribed set. -/
def Supports (S : Finset V) (P : SimpleGraph V) : Prop :=
  ∀ ⦃v w : V⦄, P.Adj v w → v ∈ S ∧ w ∈ S

/-- The prescribed graph may have isolated vertices and edges missing from G. -/
structure LinearForest [Fintype V] (S : Finset V) (P : SimpleGraph V) : Prop where
  supported : Supports S P
  acyclic : P.IsAcyclic
  degree_le : ∀ v, P.degree v ≤ 2

structure Matching [Fintype V] (S : Finset V) (M : SimpleGraph V) : Prop where
  supported : Supports S M
  degree_le : ∀ v, M.degree v ≤ 1

/-- Sides of a bipartition of the original graph, before any deletions. -/
def ProperSides (G : SimpleGraph V) (b : V → Bool) : Prop :=
  ∀ ⦃v w : V⦄, G.Adj v w → b v ≠ b w

variable [Fintype V] [DecidableEq V]

def Demand (X : Finset V) (P : SimpleGraph V) (b : V → Bool) (side : Bool) : ℕ :=
  ∑ v ∈ Xᶜ, if b v = side then 2 - P.degree v else 0

def Balanced (G : SimpleGraph V) (X : Finset V) (P : SimpleGraph V) : Prop :=
  ∀ b : V → Bool, ProperSides G b → Demand X P b true = Demand X P b false

/-- The distinguished edge needed in the odd, non-bipartite case. -/
def Marked (G : SimpleGraph V) (X : Finset V) (M : SimpleGraph V) : Prop :=
  (¬ ∃ b, ProperSides G b) → Odd Xᶜ.card → ∃ v w, G.Adj v w ∧ M.Adj v w

/-- F contains just the added edges. Its union with P on undeleted vertices
is connected and 2-regular, and the induced subgraph on S is exactly P. -/
structure Completion (G : SimpleGraph V) (X S : Finset V) (P F : SimpleGraph V) : Prop where
  allowed : F ≤ G
  avoid : ∀ ⦃v w : V⦄, F.Adj v w → v ∉ X ∧ w ∉ X
  external : ∀ ⦃v w : V⦄, F.Adj v w → ¬(v ∈ S ∧ w ∈ S)
  degree : ∀ v ∉ X, F.degree v + P.degree v = 2
  connect : ∀ v ∉ X, ∀ w ∉ X, (F ⊔ P).Reachable v w

/-- Delete X and allow the edges of the prescription. -/
abbrev augmented (G : SimpleGraph V) (X : Finset V) (P : SimpleGraph V) :=
  (G ⊔ P).induce {v | v ∉ X}

/-- A genuine Hamilton cycle with the exact induced prescription. -/
def PrescribedCycle (G : SimpleGraph V) (X S : Finset V) (P : SimpleGraph V) : Prop :=
  ∃ (v : {u : V // u ∉ X}) (p : (augmented G X P).Walk v v),
    p.IsHamiltonianCycle ∧
      ∀ a b : {u : V // u ∉ X}, a.val ∈ S → b.val ∈ S →
        (p.toSubgraph.Adj a b ↔ P.Adj a.val b.val)

/-- Input to the graph construction after contracting paths and fixing parity. -/
def MatchingCase : Prop :=
  ∃ c d₀ : ℕ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
    G.Connected → (∀ u v : V, ∃ f : G ≃g G, f u = v) →
    (∀ v, G.degree v = d) → d₀ ≤ d →
    ∀ (X S : Finset V) (M : SimpleGraph V),
    Disjoint X S → c * (X.card + S.card) ≤ d →
    Matching S M → Balanced G X M → Marked G X M →
    ∃ F, Completion G X S M F

/-- The full uniform assertion. The reciprocal of c is the allowed fraction. -/
def TheoremB : Prop :=
  ∃ c d₀ : ℕ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
    G.Connected → (∀ u v : V, ∃ f : G ≃g G, f u = v) →
    (∀ v, G.degree v = d) → d₀ ≤ d →
    ∀ (X S : Finset V) (P : SimpleGraph V),
    Disjoint X S → c * (X.card + S.card) ≤ d →
    LinearForest S P → Balanced G X P → PrescribedCycle G X S P

end VTHam.Target
