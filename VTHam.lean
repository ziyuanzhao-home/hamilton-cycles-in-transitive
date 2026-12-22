import VTHam.Development.Bounds
import VTHam.Target.Corollaries
import VTHam.Target.Endpoints

/-!
# Hamilton cycles with prescribed edges in vertex-transitive graphs

This file exports the main theorem in two equivalent normalizations.
The first uses an integral denominator for the allowed fraction.
The second states the criterion with a positive real constant.

All vertices of a prescribed linear forest outside S are isolated.
The definition of PrescribedCycle uses an actual Hamiltonian walk
and asks for equality on pairs in S in both directions.
-/

noncomputable section
open SimpleGraph
open scoped Classical

namespace VTHam
open Target

/-- The uniform extension theorem with integral budget. -/
theorem theoremB : Target.TheoremB := Scale.main

/-- An arbitrary prescribed linear forest on S, after deletion of X.
The balance condition is necessary and sufficient. -/
theorem prescribed_cycles :
    ∃ (γ : ℝ) (d₀ : ℕ), 0 < γ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, G.degree v = d) → d₀ ≤ d →
      ∀ (X S : Finset V) (P : SimpleGraph V),
      Disjoint X S → ((X.card + S.card : ℕ) : ℝ) ≤ γ * d → LinearForest S P →
      (PrescribedCycle G X S P ↔ Balanced G X P) := by
  obtain ⟨c,d₀,pos,solve⟩ := criterion_of_theoremB theoremB
  have cp : (0 : ℝ) < c := by exact_mod_cast pos
  refine ⟨1/(c:ℝ),d₀,by positivity,?_⟩
  intro V _ _ G d hc vt reg hd X S P dis hs hp
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ cp,mul_comm] at hs
  exact solve V G d hc vt reg hd X S P dis (by exact_mod_cast hs) hp

/-- The endpoints can be prescribed, subject to the bipartite obstruction. -/
theorem prescribed_ends :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ G.degree v) → ∀ x y : V, x ≠ y →
      (∀ b, ProperSides G b → b x ≠ b y) →
      ∃ p : G.Walk x y, p.IsHamiltonian :=
  paths_of_theoremB theoremB

/-- In particular the degree threshold for a Hamilton cycle is absolute. -/
theorem hamilton_cycle :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ G.degree v) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle :=
  cycles_of_theoremB theoremB

theorem isHamiltonian :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ G.degree v) → G.IsHamiltonian :=
  isHamiltonian_of_theoremB theoremB

/-- Theorem 1.1. A common absolute threshold for cycles and prescribed ends. -/
theorem hamilton_cycles_and_paths :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ G.degree v) →
      (∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle) ∧
      ∀ x y : V, x ≠ y →
        ((∃ p : G.Walk x y, p.IsHamiltonian) ↔
          (¬ ∃ b : V → Bool, ProperSides G b) ∨
          ∃ b : V → Bool, ProperSides G b ∧ b x ≠ b y) :=
  cycles_and_paths_of_theoremB theoremB

/-- Theorem 1.2. For every small matching M and every subset M' of its edges,
some Hamilton cycle uses exactly the edges of M' among those of M.
We represent M by a spanning subgraph of maximum degree at most one. -/
theorem prescribed_matching :
    ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, G.degree v = d) → d₀ ≤ d →
      ∀ M : SimpleGraph V, M ≤ G → (∀ v, M.degree v ≤ 1) →
      (M.edgeFinset.card : ℝ) ≤ c * d →
      ∀ M' : Finset (Sym2 V), M' ⊆ M.edgeFinset →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧
        p.edges.toFinset ∩ M.edgeFinset = M' := by
  obtain ⟨γ, d₀, hγ, solve⟩ := prescribed_cycles
  refine ⟨γ / 2, max d₀ 1, half_pos hγ, ?_⟩
  intro V _ _ G d hc ht hr hd M hMG hdeg hsmall M' hsub
  -- Keep both ends of every edge of M, including the edges to be avoided.
  let S := Finset.univ.filter fun v => 0 < M.degree v
  have hs : Supports S M := fun {_ _} e =>
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.degree_pos_left⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.degree_pos_right⟩⟩
  have hcard : S.card ≤ 2 * M.edgeFinset.card := by
    calc
      S.card = ∑ _v ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ S, M.degree v :=
        Finset.sum_le_sum fun _ hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v, M.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = _ := M.sum_degrees_eq_twice_card_edges
  have budget : (((∅ : Finset V).card + S.card : ℕ) : ℝ) ≤ γ * d := by
    rw [Finset.card_empty, zero_add]
    calc
      (S.card : ℝ) ≤ 2 * (M.edgeFinset.card : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * ((γ / 2) * d) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = γ * d := by ring
  let P : SimpleGraph V := fromEdgeSet (↑M' : Set (Sym2 V))
  have hPM : P ≤ M := by
    intro x y e
    have he : s(x,y) ∈ M' := e.1
    exact M.mem_edgeSet.mp (mem_edgeFinset.mp (hsub he))
  have hPG := hPM.trans hMG
  have low (v : V) : (P.neighborSet v).ncard ≤ 1 := by
    rw [ncard_neighborSet]
    exact (P.degree_le_of_le hPM).trans (hdeg v)
  have forest : LinearForest S P := by
    refine ⟨fun {_ _} e => hs (hPM e), ?_, ?_⟩
    · intro v q hq
      have hle := Set.ncard_le_ncard (q.toSubgraph.neighborSet_subset v)
      rw [hq.ncard_neighborSet_toSubgraph_eq_two q.start_mem_support] at hle
      exact (by decide : ¬2 ≤ 1) (hle.trans (low v))
    · intro v
      rw [← ncard_neighborSet]
      exact (low v).trans (by decide : 1 ≤ 2)
  have bal := balanced_empty_of_cross hr (by omega) forest.degree_le
    (fun _ hb {_ _} e => hb (hPG e))
  obtain ⟨v, p, hp, he⟩ := (solve V G d hc ht hr (by omega) ∅ S P
    (by simp) budget forest).mpr bal
  -- With no deleted vertices and P ≤ G the cycle is a cycle of G.
  let f : augmented G ∅ P →g G :=
    ⟨Subtype.val, fun {_ _} e => (sup_le (le_refl G) hPG) e⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => Subtype.ext h, fun w => ⟨⟨w, Finset.notMem_empty _⟩, rfl⟩⟩
  refine ⟨f v, p.map f, hp.map hf, ?_⟩
  apply Finset.ext
  intro e
  induction e using Sym2.inductionOn with | hf x y
  rw [Finset.mem_inter, List.mem_toFinset]
  by_cases hm : s(x,y) ∈ M.edgeFinset
  · have hxy : M.Adj x y := M.mem_edgeSet.mp (mem_edgeFinset.mp hm)
    let a : {w : V // w ∉ (∅ : Finset V)} := ⟨x, Finset.notMem_empty _⟩
    let b : {w : V // w ∉ (∅ : Finset V)} := ⟨y, Finset.notMem_empty _⟩
    have h := he a b (hs hxy).1 (hs hxy).2
    rw [Walk.adj_toSubgraph_iff_mem_edges] at h
    rw [and_iff_left hm, Walk.edges_map]
    change Sym2.map f s(a,b) ∈ p.edges.map (Sym2.map f) ↔ s(x,y) ∈ M'
    rw [List.mem_map_of_injective (Sym2.map.injective hf.1), h]
    change (s(x,y) ∈ M' ∧ x ≠ y) ↔ s(x,y) ∈ M'
    exact and_iff_left hxy.ne
  · exact iff_of_false (fun h => hm h.2) (fun h => hm (hsub h))

#print axioms hamilton_cycles_and_paths
#print axioms prescribed_matching

#print axioms theoremB
#print axioms prescribed_cycles
#print axioms prescribed_ends
#print axioms hamilton_cycle
#print axioms isHamiltonian

end VTHam
