/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! # Automorphisms and degree counts -/
noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace VT73

variable {V : Type*} {G : SimpleGraph V}

def VertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ x y : V, ∃ σ : G ≃g G, σ x = y

def Regular (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x : V, (G.neighborSet x).ncard = d

/-- Restricting an automorphism to a neighbourhood gives a bijection. -/
lemma VertexTransitive.regular [Fintype V] (h : VertexTransitive G) (x : V) :
    Regular G (G.neighborSet x).ncard := by
  intro y
  obtain ⟨σ,hσ⟩ := h y x
  have him : σ '' (G.neighborSet y) = G.neighborSet x := by
    rw [← hσ]
    ext z
    obtain ⟨t,rfl⟩ := σ.surjective z
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, σ.injective.eq_iff,
      exists_eq_right]
    exact σ.map_rel_iff.symm
  rw [← him, Set.ncard_image_of_injective _ σ.injective]

lemma Regular.edge_count [Fintype V] {d : ℕ} (h : Regular G d) :
    2 * G.edgeSet.ncard = Fintype.card V * d := by
  classical
  have hd : ∀ v, G.degree v = d := fun v => (G.ncard_neighborSet v).symm.trans (h v)
  calc
    _ = 2 * G.edgeFinset.card := by
      rw [← SimpleGraph.card_edgeSet, Set.fintypeCard_eq_ncard]
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ = _ := by simp [hd]

def Simplified.hit (s : Set V) (x : V) : ℝ := if x ∈ s then 1 else 0

end VT73
end
