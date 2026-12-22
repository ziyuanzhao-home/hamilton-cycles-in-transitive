import VTHam

/-!
Reader's checks. Run after building the project. This file is a
consumer of the public theorems and is not imported by the proof.

The four examples below use only Mathlib notions in their statements.
-/

open SimpleGraph
open scoped Classical

/-- info: 'VTHam.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VTHam.theoremB

/-- info: 'VTHam.prescribed_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VTHam.prescribed_cycles

/-- info: 'VTHam.prescribed_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VTHam.prescribed_ends

/-- info: 'VTHam.hamilton_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VTHam.hamilton_cycle

/-- info: 'VTHam.isHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VTHam.isHamiltonian

/-- info: 'VTHam.hamilton_cycles_and_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VTHam.hamilton_cycles_and_paths

/-- info: 'VTHam.prescribed_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VTHam.prescribed_matching

-- State the two alternatives using ordinary proper two-colourings.
example :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ G.degree v) →
      (∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle) ∧
      ∀ x y : V, x ≠ y →
        ((∃ p : G.Walk x y, p.IsHamiltonian) ↔
          (¬ ∃ b : V → Bool, (∀ ⦃u v⦄, G.Adj u v → b u ≠ b v)) ∨
          ∃ b : V → Bool, (∀ ⦃u v⦄, G.Adj u v → b u ≠ b v) ∧ b x ≠ b y) :=
  VTHam.hamilton_cycles_and_paths

-- Test the exact intersection for every subset of the matching.
example :
    ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, G.degree v = d) → d₀ ≤ d →
      ∀ M : SimpleGraph V, M ≤ G → (∀ v, M.degree v ≤ 1) →
      (M.edgeFinset.card : ℝ) ≤ c * d →
      ∀ M' : Finset (Sym2 V), M' ⊆ M.edgeFinset →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧
        p.edges.toFinset ∩ M.edgeFinset = M' :=
  VTHam.prescribed_matching

-- The threshold precedes every choice of a graph.
example :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected →
      (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ G.degree v) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle :=
  VTHam.hamilton_cycle

-- Expand the prescribed forest, the cycle condition and both demands.
example :
    ∃ (γ : ℝ) (d₀ : ℕ), 0 < γ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, G.degree v = d) → d₀ ≤ d →
      ∀ (X S : Finset V) (P : SimpleGraph V),
      Disjoint X S → ((X.card + S.card : ℕ) : ℝ) ≤ γ * d →
      (∀ x y, P.Adj x y → x ∈ S ∧ y ∈ S) → P.IsAcyclic → (∀ v, P.degree v ≤ 2) →
      ((∃ (v : {x : V // x ∉ X}) (p : ((G ⊔ P).induce {x | x ∉ X}).Walk v v),
        p.IsHamiltonianCycle ∧
        ∀ x y : {x : V // x ∉ X}, x.val ∈ S → y.val ∈ S →
          (p.toSubgraph.Adj x y ↔ P.Adj x.val y.val)) ↔
       ∀ b : V → Bool, (∀ x y, G.Adj x y → b x ≠ b y) →
        (∑ v ∈ Xᶜ, if b v = true then 2 - P.degree v else 0) =
        (∑ v ∈ Xᶜ, if b v = false then 2 - P.degree v else 0)) := by
  obtain ⟨γ,d₀,pos,h⟩ := VTHam.prescribed_cycles
  refine ⟨γ,d₀,pos,?_⟩
  intro V _ _ G d conn vt reg large X S P dis small inside acyclic low
  have claim := h V G d conn vt reg large X S P dis small
    ⟨fun _ _ e => inside _ _ e,acyclic,low⟩
  constructor
  · intro cyc b hb
    exact claim.mp cyc b (fun _ _ e => hb _ _ e)
  · intro equal
    exact claim.mpr (fun b hb => equal b (fun _ _ e => hb e))
