import VTHam.Target.Corollaries

/-! # Hamilton cycles and the possible ends of a Hamilton path -/

open SimpleGraph
open scoped Classical

namespace VTHam.Target

private lemma same_colour {V : Type} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (b : V → Bool) (hb : ProperSides G b) :
    b x = b y ↔ p.length % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have different := hb e
    have flip : b u = b w ↔ ¬ b v = b w := by
      revert different
      cases b u <;> cases b v <;> cases b w <;> decide
    rw [flip, ih, Walk.length_cons]
    omega

theorem cycles_and_paths_of_theoremB (h : TheoremB) :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ G.degree v) →
      (∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle) ∧
      ∀ x y : V, x ≠ y →
        ((∃ p : G.Walk x y, p.IsHamiltonian) ↔
          (¬ ∃ b : V → Bool, ProperSides G b) ∨
          ∃ b : V → Bool, ProperSides G b ∧ b x ≠ b y) := by
  obtain ⟨a, cycles⟩ := cycles_of_theoremB h
  obtain ⟨c, paths⟩ := paths_of_theoremB h
  refine ⟨max a c, ?_⟩
  intro V _ _ G conn trans high
  obtain ⟨v, C, hc⟩ := cycles V G conn trans (fun z => (max_le_iff.mp (high z)).1)
  refine ⟨⟨v, C, hc⟩, ?_⟩
  intro x y ne
  constructor
  · rintro ⟨p, hp⟩
    by_cases bip : ∃ b, ProperSides G b
    · obtain ⟨b, hb⟩ := bip
      refine Or.inr ⟨b, hb, ?_⟩
      intro eq
      have he := (same_colour C b hb).mp rfl
      have ho := (same_colour p b hb).mp eq
      have nz := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
      rw [hc.length_eq] at he
      rw [hp.length_eq] at ho
      omega
    · exact Or.inl bip
  · intro allowed
    apply paths V G conn trans (fun z => (max_le_iff.mp (high z)).2) x y ne
    intro b hb eq
    rcases allowed with none | ⟨b', hb', opp⟩
    · exact none ⟨b, hb⟩
    obtain ⟨q⟩ := conn.preconnected x y
    exact opp ((same_colour q b' hb').mpr ((same_colour q b hb).mp eq))

end VTHam.Target
