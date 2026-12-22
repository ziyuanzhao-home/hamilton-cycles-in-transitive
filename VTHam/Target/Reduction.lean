import VTHam.Target.Cycle

/-! # Uniform reduction from the normalized matching case -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

lemma threshold_margin {c n d : ℕ} (hc : 0 < c) (hd : 4 * c ≤ d)
    (h : 2 * c * n ≤ d) : n < d ∧ c * (n + 2) ≤ d := by
  have h₁ : n ≤ c * n := by simpa using Nat.mul_le_mul_right n hc
  rw [mul_assoc] at h
  rw [mul_add, mul_comm c 2]
  omega

/-- Contract every path, solve the parity-adjusted matching instance, and
restore the old graph. The bound for the caller allows *all* instances with
at most n + 2 exceptional vertices. -/
lemma complete_forest {V : Type*} [Fintype V] [DecidableEq V]
    {G P : SimpleGraph V} {X S : Finset V} {d : ℕ}
    (hc : G.Connected) (hd : ∀ v, G.degree v = d)
    (h : Disjoint X S) (hsize : X.card + S.card < d)
    (hP : LinearForest S P) (hb : Balanced G X P)
    (solve : ∀ (X' S' : Finset V) (M : SimpleGraph V), Disjoint X' S' →
      X'.card + S'.card ≤ X.card + S.card + 2 → Matching S' M →
      Balanced G X' M → Marked G X' M → ∃ F, Completion G X' S' M F) :
    ∃ F, Completion G X S P F := by
  have hcard := contract_card h P
  have hlt := hcard.trans_lt hsize
  have hsol : ∃ F, Completion G (X ∪ interior S P) (S \ interior S P) (endPairs P) F := by
    refine complete_matching hc hd (contract_disjoint h P) hlt hP.endPairs_matching
      (hP.balanced_contract hb) ?_
    intro S' M' hdis hbound
    exact solve _ _ _ hdis (by omega)
  obtain ⟨F,hF⟩ := hsol
  exact ⟨F,hP.restore h hF⟩

/-- The uniform forest theorem with honest walks. One may halve the
normalized fraction and enlarge the degree threshold to at least 4c. -/
theorem theoremB_of_matchingCase : MatchingCase → TheoremB := by
  rintro ⟨c,d₀,hc,solve⟩
  refine ⟨2*c, max d₀ (4*c), by omega, ?_⟩
  intro V _ _ G d hconn htrans hreg hd X S P hdis hsize hp hb
  obtain ⟨hd₀,hmin⟩ := max_le_iff.mp hd
  obtain ⟨hlt,hbound⟩ := threshold_margin hc hmin hsize
  have hne : ∃ v, v ∉ X := by
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨w,hw,_⟩ := neighbor_outside (G := G) (U := X) v (by rw [hreg]; omega)
    exact ⟨w,hw⟩
  have hsol : ∃ F, Completion G X S P F := by
    refine complete_forest hconn hreg hdis hlt hp hb ?_
    intro X' S' M hdis' hsize'
    exact solve V G d hconn htrans hreg hd₀ X' S' M hdis'
      ((Nat.mul_le_mul_left c hsize').trans hbound)
  obtain ⟨F,hF⟩ := hsol
  exact hF.prescribedCycle hp.supported hdis hne

end VTHam.Target
