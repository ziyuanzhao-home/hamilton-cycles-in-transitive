import VTHam.Target.Cycle
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # The two remaining degree sums -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} {G P F : SimpleGraph V} {b : V → Bool}

/-- The Boolean coloring test is equivalent to Mathlib bipartiteness. -/
theorem bipartite_iff_properSides : G.IsBipartite ↔ ∃ b, ProperSides G b := by
  constructor
  · intro h
    obtain ⟨s,t,hst⟩ := h.exists_isBipartiteWith
    refine ⟨fun v => decide (v ∈ s), fun {v w} he => ?_⟩
    rcases hst.mem_of_adj he with ⟨hv,hw⟩ | ⟨hv,hw⟩
    · simp [hv, Set.disjoint_right.mp hst.disjoint hw]
    · simp [hw, Set.disjoint_right.mp hst.disjoint hv]
  · rintro ⟨b,hb⟩
    suffices h : G.IsBipartiteWith {v | b v = true} {v | b v = false} from h.isBipartite
    refine ⟨Set.disjoint_left.mpr (by simp), fun {v w} he => ?_⟩
    have := hb he
    cases hv : b v <;> cases hw : b w <;> simp_all

variable [Fintype V]

def colorSide (b : V → Bool) (i : Bool) : Finset V := Finset.univ.filter (fun v => b v = i)

lemma ProperSides.degree_sums (hb : ProperSides G b) :
    ∑ v ∈ colorSide b true, G.degree v = ∑ v ∈ colorSide b false, G.degree v := by
  apply isBipartiteWith_sum_degrees_eq
  constructor
  · apply Set.disjoint_left.mpr
    simp [colorSide]
  · intro v w he
    have := hb he
    cases hv : b v <;> cases hw : b w <;> simp_all [colorSide]

lemma ProperSides.card_sides {d : ℕ} (hb : ProperSides G b)
    (hreg : ∀ v, G.degree v = d) (hd : 0 < d) :
    (colorSide b true).card = (colorSide b false).card := by
  have hs := hb.degree_sums
  simp only [hreg, Finset.sum_const, smul_eq_mul] at hs
  exact Nat.mul_right_cancel hd hs

variable [DecidableEq V] {X S : Finset V}

/-- A necessary balance condition, since every added edge contributes on
both sides and deleted vertices are isolated in the added graph. -/
lemma Completion.balanced (hc : Completion G X S P F) : Balanced G X P := by
  intro b hb
  have hd (i : Bool) : Demand X P b i = ∑ v ∈ colorSide b i, F.degree v := by
    unfold colorSide Demand
    rw [Finset.sum_filter]
    calc
      _ = ∑ v ∈ Xᶜ, if b v = i then F.degree v else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have := hc.degree v (Finset.mem_compl.mp hv)
        split <;> omega
      _ = _ := by
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hn => ?_
        have hv : v ∈ X := by simpa using hn
        have hzero : F.degree v = 0 :=
          (F.degree_eq_zero v).mpr fun _ e => (hc.avoid e).1 hv
        simp [hzero]
  have hF : ProperSides F b := fun {_ _} e => hb (hc.allowed e)
  exact (hd true).trans (hF.degree_sums.trans (hd false).symm)

/-- With no deletions, a prescription using only cross-side edges is
automatically balanced in a positive-degree regular graph. -/
lemma balanced_empty_of_cross {d : ℕ} (hreg : ∀ v, G.degree v = d) (hd : 0 < d)
    (hp : ∀ v, P.degree v ≤ 2) (hcross : ∀ b, ProperSides G b → ProperSides P b) :
    Balanced G ∅ P := by
  intro b hb
  have hsum (i : Bool) :
      Demand ∅ P b i + (∑ v ∈ colorSide b i, P.degree v) = (colorSide b i).card * 2 := by
    have heq : Demand ∅ P b i = ∑ v ∈ colorSide b i, (2 - P.degree v) := by
      simp only [Demand, colorSide, Finset.compl_empty, Finset.sum_filter]
    rw [heq, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ colorSide b i, 2 :=
        Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hp v)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hl := hsum true
  rw [hb.card_sides hreg hd, (hcross b hb).degree_sums] at hl
  exact Nat.add_right_cancel (hl.trans (hsum false).symm)

end VTHam.Target
