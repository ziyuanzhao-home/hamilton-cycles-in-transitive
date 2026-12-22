import VTHam.Layers.SignedHall
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A6. Charging a family of paper routes against a cut

The traversal count is symmetric, so both orientations of a physical
edge draw from the same multiplicity budget. Parallel labelled support
graphs contribute additively to the budget.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace VTHam.Layers.Paper

variable {V I K : Type*} [Fintype V] [Fintype I] [Fintype K] {G : SimpleGraph V}

def price (J : SimpleGraph V) (F : V → ℝ) :=
  (∑ u, ∑ v, if J.Adj u v then |F u - F v| else 0) / 2

def traversals {x y : V} (w : G.Walk x y) (u v : V) := w.edges.count s(u,v)

lemma sum_step (F : V → ℝ) (x y : V) (ne : x ≠ y) :
    ∑ u, ∑ v, (if s(x,y) = s(u,v) then |F u - F v| else 0) =
      2 * |F x - F y| := by
  have pair (u v) : (if s(x,y) = s(u,v) then |F u - F v| else 0) =
      (if x = u ∧ y = v then |F x - F y| else 0) +
      (if y = u ∧ x = v then |F x - F y| else 0) := by
    by_cases a : x = u ∧ y = v
    · obtain ⟨rfl,rfl⟩ := a
      simp [ne,ne.symm]
    by_cases b : y = u ∧ x = v
    · obtain ⟨rfl,rfl⟩ := b
      simp [ne,ne.symm,Sym2.eq_swap,abs_sub_comm (F y)]
    have n : s(x,y) ≠ s(u,v) := by
      rw [Ne,Sym2.eq_iff]
      tauto
    simp [a,b,n]
  simp only [pair,sum_add_distrib,ite_and]
  simp [two_mul]

lemma route {x y : V} (w : G.Walk x y) (F : V → ℝ) :
    2*|F x-F y| ≤ ∑ u, ∑ v, (traversals w u v : ℝ) * |F u-F v| := by
  induction w with
  | nil => simp [traversals]
  | @cons a b c h w ih =>
    have step (u v : V) :
        (traversals (.cons h w) u v:ℝ) * |F u-F v| =
        (traversals w u v:ℝ) * |F u-F v| +
          (if s(a,b) = s(u,v) then |F u-F v| else 0) := by
      simp [traversals,List.count_cons,add_mul,ite_mul]
    simp only [step,sum_add_distrib,sum_step F a b h.ne]
    linarith only [ih,abs_sub_le (F a) (F b) (F c)]

lemma permute {T : Type*} [Fintype T] (f : T → V → V → ℝ) :
      (∑ i, ∑ u, ∑ v, f i u v) = ∑ u, ∑ v, ∑ i, f i u v := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

theorem charge (a b : I → V) (w : ∀ i, G.Walk (a i) (b i))
    (J : K → SimpleGraph V) (m : K → ℕ)
    (uses : ∀ u v, (∑ i, traversals (w i) u v) ≤
      ∑ j, if (J j).Adj u v then m j else 0) (F : V → ℝ) :
    (∑ i, |F (a i)-F (b i)|) ≤ ∑ j, (m j:ℝ) * price (J j) F := by
  let A (i : I) (u v : V) := (traversals (w i) u v:ℝ) * |F u-F v|
  let B (j : K) (u v : V) := (m j:ℝ) * if (J j).Adj u v then |F u-F v| else 0
  have one (u v) : (∑ i, A i u v) ≤ ∑ j, B j u v := by
    have raw : (∑ i, (traversals (w i) u v:ℝ)) ≤
        ∑ j, if (J j).Adj u v then (m j:ℝ) else 0 := by exact_mod_cast uses u v
    simp only [A, ← sum_mul]
    refine (mul_le_mul_of_nonneg_right raw (abs_nonneg (F u-F v))).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases adj : (J j).Adj u v <;> simp [B,adj]
  have h := sum_le_sum (s := univ) (fun i _ => route (w i) F)
  change (∑ i, 2*|F (a i)-F (b i)|) ≤ ∑ i, ∑ u, ∑ v, A i u v at h
  rw [← mul_sum,permute A] at h
  have mid := h.trans (sum_le_sum (s := univ)
    fun u _ => sum_le_sum (s := univ) fun v _ => one u v)
  rw [← permute B] at mid
  simp only [B,← Finset.mul_sum] at mid
  simp only [price,← mul_div_assoc,← Finset.sum_div]
  linarith only [mid]

end VTHam.Layers.Paper
