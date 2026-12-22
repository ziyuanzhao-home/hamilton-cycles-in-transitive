/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.Basic

/-!
# Frequency of pairs in a family of vertex sets

We count copies with multiplicity. A pair meeting the threshold
has both endpoints in at least a `1 / K` fraction of the sets through
either one. Only the last two lemmas need transitivity.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace VT73.Six

open VT73.Simplified
variable {V Ω : Type} [Fintype V] [Fintype Ω] {G : SimpleGraph V}
    {d : ℕ} {q K : ℝ} {A : Ω → Set V}

def total (A : Ω → Set V) (x : V) := ∑ i, hit (A i) x
def together (A : Ω → Set V) (x y : V) := ∑ i, hit (A i) x * hit (A i) y

def frequent (G : SimpleGraph V) (A : Ω → Set V) (q K : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ q ≤ K * together A x y
  symm.symm x y h := by
    have rev : together A y x = together A x y :=
      sum_congr rfl (fun _ _ => mul_comm _ _)
    exact ⟨h.1.symm,h.2.trans_eq (congrArg (K * ·) rev.symm)⟩
  loopless.irrefl x h := G.loopless.irrefl x h.1

private lemma reduce_sum (S : Set V) (f : V → ℝ) :
    (∑ x, hit S x * f x) = ∑ x : S, f x := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ S)]
  have h (x : {x // x ∉ S}) : hit S x.val * f x.val = 0 := by simp [hit,x.property]
  have k (x : S) : hit S x.val * f x.val = f x.val := by simp [hit,x.property]
  simp only [h,k,sum_const_zero,add_zero]

private lemma row_size (G : SimpleGraph V) (x : V) :
    (∑ y, if G.Adj x y then (1:ℝ) else 0) = (G.degree x : ℝ) := by
  have h := reduce_sum (G.neighborSet x) (fun _ => (1:ℝ))
  have k : (∑ y, hit (G.neighborSet x) y) = ((G.neighborSet x).ncard:ℝ) := by
    simpa [Set.ncard_eq_toFinset_card'] using h
  rw [← G.ncard_neighborSet x,← k]
  exact sum_congr rfl fun y _ => by by_cases a : G.Adj x y <;> simp [hit,a]

lemma ordered_count (G : SimpleGraph V) :
    (∑ x, ∑ y, if G.Adj x y then (1:ℝ) else 0) = 2 * (G.edgeSet.ncard:ℝ) := by
  have n : G.edgeSet.ncard = G.edgeFinset.card := by
    exact G.coe_edgeFinset ▸ Set.ncard_coe_finset _
  have pairs := congrArg (fun n : ℕ => (n:ℝ)) G.sum_degrees_eq_twice_card_edges
  rw [n]
  simp only [row_size]
  push_cast at pairs
  exact pairs

private lemma copy_mass (A : Ω → Set V) (eq : ∀ x, total A x = q) :
    (∑ i, ((A i).ncard : ℝ)) = (Fintype.card V : ℝ) * q := by
  have count (S : Set V) : (S.ncard : ℝ) = ∑ x, hit S x := by
    simpa [Set.ncard_eq_toFinset_card'] using (reduce_sum S (fun _ => 1)).symm
  simp_rw [count]
  rw [sum_comm]
  change (∑ x, total A x) = _
  simp [eq]

/-- Weight each directed edge by the number of sets in which it occurs. -/
private lemma edge_mass (G : SimpleGraph V) (A : Ω → Set V) :
    (∑ x, ∑ y, together A x y * (if G.Adj x y then (1:ℝ) else 0)) =
      ∑ i, 2 * ((G.induce (A i)).edgeSet.ncard : ℝ) := by
  let a (x y : V) : ℝ := if G.Adj x y then 1 else 0
  have inside (S : Set V) :
      (∑ x, ∑ y, hit S x * hit S y * a x y) = 2 * ((G.induce S).edgeSet.ncard : ℝ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, reduce_sum]
    exact ordered_count (G.induce S)
  simp_rw [together, Finset.sum_mul]
  simp_rw [← inside]
  rw [sum_comm (f := fun i x => ∑ y, hit (A i) x * hit (A i) y * a x y)]
  exact sum_congr rfl fun x _ => sum_comm

omit [Fintype V] in
/-- For each directed edge we allow a contribution of q, then charge
the excess to the frequent subgraph. The largest possible excess is
`(K - 1) * q`, since the edge occurs at most as often as its tail. -/
private lemma excess (kp : 0 < K) (eq : ∀ x, total A x = q) (x y : V) :
    K * (together A x y * (if G.Adj x y then (1 : ℝ) else 0)) ≤
      q * (if G.Adj x y then (1 : ℝ) else 0) +
      (K-1) * q * (if (frequent G A q K).Adj x y then (1 : ℝ) else 0) := by
  by_cases e : G.Adj x y
  · by_cases t : q ≤ K * together A x y
    · have upper : together A x y ≤ q := by
        rw [← eq x]
        apply sum_le_sum
        intro i _
        by_cases h : x ∈ A i <;> by_cases m : y ∈ A i <;> simp [hit, h, m]
      have adj : (frequent G A q K).Adj x y := ⟨e, t⟩
      simp only [ite_eq_left adj, ite_eq_left e, mul_one]
      linarith only [mul_le_mul_of_nonneg_left upper kp.le]
    · have no : ¬(frequent G A q K).Adj x y := fun a => t a.2
      simpa only [ite_eq_left e, ite_eq_right no, mul_one, mul_zero, add_zero] using
        (lt_of_not_ge t).le
  · have no : ¬(frequent G A q K).Adj x y := fun a => e a.1
    simp [e, no]

theorem frequent_large (qp : 0 < q) (kp : 0 < K) (eq : ∀ x, total A x = q)
    (reg : Regular G d) (dense : ∀ i, (d:ℝ) * (A i).ncard ≤
        K * (G.induce (A i)).edgeSet.ncard) :
    (Fintype.card V:ℝ)*d ≤ K * (2*((frequent G A q K).edgeSet.ncard:ℝ)) := by
  have degrees : (∑ x, ∑ y, if G.Adj x y then (1:ℝ) else 0) =
      (Fintype.card V:ℝ)*d := by
    have r (x : V) : G.degree x = d := (G.ncard_neighborSet x).symm.trans (reg x)
    simp_rw [row_size, r]
    simp
  have upper := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun y _ => excess (G := G) kp eq x y
  simp only [sum_add_distrib, ← Finset.mul_sum] at upper
  rw [degrees, edge_mass, ordered_count] at upper
  have lower := sum_le_sum (s := univ) fun i _ => dense i
  rw [← Finset.mul_sum, ← Finset.mul_sum, copy_mass A eq] at lower
  rw [← Finset.mul_sum] at upper
  have sharp : (Fintype.card V:ℝ) * d ≤
      (K-1) * (2 * ((frequent G A q K).edgeSet.ncard : ℝ)) := by
    apply le_of_mul_le_mul_left _ qp
    linarith only [upper, lower]
  exact sharp.trans (mul_le_mul_of_nonneg_right (sub_le_self K zero_le_one)
    (mul_nonneg zero_le_two (Nat.cast_nonneg _)))

/-- A copy is indexed by a map back to the original set. -/
def copies (G : SimpleGraph V) (U : Set V) (φ : G ≃g G) := φ ⁻¹' U

omit [Fintype V] in
private lemma bijective_on_copy (U : Set V) (φ : G ≃g G) :
    Set.BijOn φ (copies G U φ) U :=
  φ.bijective.bijOn_preimage

lemma copies_card (U : Set V) (φ : G ≃g G) : (copies G U φ).ncard = U.ncard :=
  (bijective_on_copy U φ).ncard_eq

lemma copies_edges (U : Set V) (φ : G ≃g G) :
    (G.induce (copies G U φ)).edgeSet.ncard = (G.induce U).edgeSet.ncard := by
  exact Set.ncard_congr' (φ.induce (bijective_on_copy U φ)).mapEdgeSet

variable [Fintype (G ≃g G)] {U : Set V}

omit [Fintype V] in
/-- Reindex all copies at once. This applies to any statistic of a copy. -/
private lemma precompose (U : Set V) (φ : G ≃g G) (f : Set V → ℝ) :
    (∑ ψ, f (φ ⁻¹' copies G U ψ)) = ∑ ψ, f (copies G U ψ) := by
  let e : Equiv.Perm (G ≃g G) :=
    { toFun ψ := φ.trans ψ
      invFun ψ := φ.symm.trans ψ
      left_inv ψ := by apply RelIso.ext; intro v; simp
      right_inv ψ := by apply RelIso.ext; intro v; simp }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma uniform_copies (vt : VertexTransitive G) (ne : U.Nonempty) :
    ∃ q : ℝ, 0 < q ∧ ∀ x, total (copies G U) x = q := by
  obtain ⟨u, hu⟩ := ne
  refine ⟨total (copies G U) u, ?_, fun x => ?_⟩
  · apply sum_pos'
    · intro i _
      unfold hit
      split <;> simp
    · exact ⟨SimpleGraph.Iso.refl, mem_univ _, by
        change 0 < hit U u
        simp [hit, hu]⟩
  · obtain ⟨φ, rfl⟩ := vt u x
    exact precompose U φ (fun S => hit S u)

theorem frequent_transitive (vt : VertexTransitive G) (U : Set V) (q K : ℝ) :
    VertexTransitive (frequent G (copies G U) q K) := by
  intro x y
  obtain ⟨φ,xy⟩ := vt x y
  let pair (a b : V) (S : Set V) := hit S a * hit S b
  have fixed (a b : V) : q ≤ K*together (copies G U) (φ a) (φ b) ↔
      q ≤ K*together (copies G U) a b :=
    iff_of_eq (congrArg (fun t : ℝ => q ≤ K*t) (precompose U φ (pair a b)))
  refine ⟨⟨φ.toEquiv,?_⟩,xy⟩
  exact fun {a b} => and_congr φ.map_adj_iff (fixed a b)

end VT73.Six


