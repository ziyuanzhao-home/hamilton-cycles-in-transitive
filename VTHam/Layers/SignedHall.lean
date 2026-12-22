import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A6. Hall's theorem in the signed-cut form

For a vertex set A and its full neighbourhood N, two increasing binary
functions measure |A| − |N| after subtracting one constant. This treats
both shores without a decomposition of A.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace VTHam.Layers.Hall

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {σ : V → ℝ}

def Increasing (G : SimpleGraph V) (σ : V → ℝ) (F : V → ℝ) :=
  ∀ ⦃x y⦄, G.Adj x y → σ x = 1 → F x ≤ F y

def Valid (G : SimpleGraph V) (σ : V → ℝ) : Prop :=
  ∀ F : V → ℝ, (∀ v, F v = 0 ∨ F v = 1) → Increasing G σ F → ∑ v, σ v*F v ≤ 0

def bit (S : Set V) (v : V) : ℝ := if v ∈ S then 1 else 0

lemma sum_bit (S : Set V) : ∑ v, bit S v = (S.ncard:ℝ) := by
  have eq : univ.filter (fun v => v ∈ S) = S.toFinset := by ext; simp
  unfold bit
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,Set.ncard_eq_toFinset_card' S]

lemma increase {S : Set V} {x y : V} (h : G.Adj x y) :
    bit S x ≤ bit (⋃ v ∈ S, G.neighborSet v) y := by
  by_cases hx : x ∈ S
  · have hy : y ∈ ⋃ v ∈ S, G.neighborSet v :=
      Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,h⟩⟩
    simp [bit,hx,hy]
  · rw [bit,if_neg hx,bit]
    split <;> simp

theorem neighborhoods (side : ∀ x, σ x = 1 ∨ σ x = -1)
    (opp : ∀ ⦃x y⦄, G.Adj x y → σ x = -σ y)
    (bal : ∑ x, σ x = 0) (ok : Valid G σ) (A : Set V) :
    A.ncard ≤ (⋃ v ∈ A, G.neighborSet v).ncard := by
  let N := ⋃ v ∈ A, G.neighborSet v
  let F (v : V) := if σ v = 1 then bit A v else bit N v
  let H (v : V) := if σ v = 1 then 1 - bit N v else 1 - bit A v
  have bound (S : Set V) (v : V) : bit S v = 0 ∨ bit S v = 1 := by
    unfold bit
    split <;> simp
  have bF (v) : F v = 0 ∨ F v = 1 := by unfold F; split <;> exact bound _ _
  have bH (v) : H v = 0 ∨ H v = 1 := by
    rcases bound N v with a|a <;> rcases bound A v with b|b <;>
      unfold H <;> split <;> norm_num [a,b]
  have incF : Increasing G σ F := by
    intro x y h sx
    have sy : σ y ≠ 1 := by linarith only [opp h,sx]
    simpa only [F,if_pos sx,if_neg sy] using (increase (S := A) h)
  have incH : Increasing G σ H := by
    intro x y h sx
    have sy : σ y ≠ 1 := by linarith only [opp h,sx]
    simp only [H,if_pos sx,if_neg sy]
    exact sub_le_sub_left (increase (S := A) h.symm) _
  have eq (v) : bit A v - bit N v = σ v*F v + σ v*H v - σ v := by
    rcases side v with e|e <;> norm_num [F,H,e] <;> ring
  have compare : (A.ncard:ℝ) - N.ncard ≤ 0 := by
    rw [← sum_bit, ← sum_bit, ← sum_sub_distrib]
    simp only [eq,sum_sub_distrib,sum_add_distrib,bal,sub_zero]
    exact add_nonpos (ok F bF incF) (ok H bH incH)
  exact_mod_cast (sub_nonpos.mp compare)

theorem matching (side : ∀ x, σ x = 1 ∨ σ x = -1)
    (opp : ∀ ⦃x y⦄, G.Adj x y → σ x = -σ y)
    (bal : ∑ x, σ x = 0) (ok : Valid G σ) :
    ∃ m : G.Subgraph, m.IsPerfectMatching := by
  have bip : G.IsBipartiteWith {x | σ x = 1} {x | σ x ≠ 1} := by
    refine ⟨Set.disjoint_left.mpr (fun _ a b => b a), ?_⟩
    intro x y h
    rcases side x with sx|sx
    · exact Or.inl ⟨sx,show σ y ≠ 1 by linarith only [opp h,sx]⟩
    · exact Or.inr ⟨show σ x ≠ 1 by linarith only [sx],show σ y = 1 by linarith only [opp h,sx]⟩
  exact exists_isPerfectMatching_of_forall_ncard_le bip (neighborhoods side opp bal ok)

end VTHam.Layers.Hall
