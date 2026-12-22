import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card.Arithmetic

/-!
Short gates, first step. Balls are defined by walks, so the ambient
graph is allowed to be disconnected. A path is retained when every
subinterval is controlled by the ambient distance between its ends.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} {Γ J : SimpleGraph V} {a x y : V}

def ball (J : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {w | ∃ p : J.Walk v w, p.length ≤ r}

lemma ball_mono (v : V) {r s : ℕ} (h : r ≤ s) : ball J v r ⊆ ball J v s := by
  rintro _ ⟨p, hp⟩
  exact ⟨p, hp.trans h⟩

lemma through_ball {v : V} {s : ℕ} (hx : x ∈ ball J v s) (hy : y ∈ ball J v s) :
    y ∈ ball J x (2 * s) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨p.reverse.append q, by rw [Walk.length_append, Walk.length_reverse]; omega⟩

lemma ncard_cover [Finite V] (S : Set V) (f : V → Set V) {N : ℕ}
    (h : ∀ x ∈ S, (f x).ncard ≤ N) :
    (⋃ x : S, f x.val).ncard ≤ S.ncard * N := by
  let _ := Fintype.ofFinite ↥S
  refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
  calc
    _ ≤ ∑ _ : S, N := Finset.sum_le_sum (fun x _ ↦ h x.val x.property)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Set.fintypeCard_eq_ncard]

lemma ball_bound [Finite V] {K : ℕ}
    (deg : ∀ x, (J.neighborSet x).ncard + 1 ≤ K) (r : ℕ) (v : V) :
    (ball J v r).ncard ≤ K ^ r := by
  induction r generalizing v with
  | zero =>
    have sub : ball J v 0 ⊆ {v} := by
      rintro y ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ p => simp at hp
    simpa using Set.ncard_le_ncard sub
  | succ r ih =>
    let S := insert v (J.neighborSet v)
    have sub : ball J v (r + 1) ⊆ ⋃ x : S, ball J x.val r := by
      rintro y ⟨p, hp⟩
      cases p with
      | nil => exact Set.mem_iUnion.mpr ⟨⟨v, .inl rfl⟩, .nil, Nat.zero_le _⟩
      | @cons v x y e p =>
        exact Set.mem_iUnion.mpr ⟨⟨x, .inr e⟩, p, Nat.le_of_succ_le_succ hp⟩
    refine (Set.ncard_le_ncard sub).trans ((ncard_cover S (fun x ↦ ball J x r)
      (fun x _ ↦ ih x)).trans ?_)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ ((Set.ncard_insert_le _ _).trans (deg v))

namespace Short

def vertices (p : Γ.Walk a x) : Set V := {z | z ∈ p.support}

def Good (J : SimpleGraph V) (p : Γ.Walk a x) : Prop :=
  ∀ i j r : ℕ, i ≤ j → j ≤ p.length →
    p.getVert j ∈ ball J (p.getVert i) r → j ≤ i + 100 * (r + 1)

variable {p : Γ.Walk a x}

lemma good_nil (J : SimpleGraph V) (a : V) : Good J (Walk.nil : Γ.Walk a a) := by
  intro i j r _ h _
  rw [Walk.length_nil] at h
  omega

lemma Good.take (g : Good J p) (k : ℕ) : Good J (p.take k) := by
  intro i j r h₁ h₂ h
  rw [Walk.take_length, le_inf_iff] at h₂
  have h₃ : j ≤ k := by omega
  have h₄ : j ≤ p.length := by omega
  rw [Walk.take_getVert, Walk.take_getVert, inf_eq_right.mpr h₃,
    inf_eq_right.mpr (h₁.trans h₃)] at h
  exact g _ _ _ h₁ h₄ h

lemma old_vert (e : Γ.Adj x y) {k : ℕ} (hk : k ≤ p.length) :
    (p.concat e).getVert k = p.getVert k := by
  rw [Walk.concat_eq_append, Walk.getVert_append', ite_eq_left hk]

/-- A bad extension is counted at an ancestor, with a loss depending
only on the length back to that ancestor. -/
lemma Good.bad (g : Good J p) (e : Γ.Adj x y) (bad : ¬Good J (p.concat e)) :
    ∃ i ≤ p.length, y ∈ ball J (p.getVert i) ((p.length + 1 - i) / 100) := by
  unfold Good at bad
  push Not at bad
  obtain ⟨i, j, r, hij, hj, h, far⟩ := bad
  rw [Walk.length_concat] at hj
  by_cases hj' : j ≤ p.length
  · rw [old_vert e hj', old_vert e (hij.trans hj')] at h
    exact (far.not_ge (g _ _ _ hij hj' h)).elim
  have hi : i ≤ p.length := by omega
  have he : j = (p.concat e).length := by rw [Walk.length_concat]; omega
  rw [he, Walk.getVert_length, old_vert e hi] at h
  exact ⟨i, hi, ball_mono _ (by omega) h⟩

lemma vertices_size [Finite V] (p : Γ.Walk a x) : (vertices p).ncard ≤ p.length + 1 := by
  have sub : vertices p ⊆ p.getVert '' (↑(Finset.range (p.length + 1)) : Set ℕ) := by
    intro y hy
    obtain ⟨n, h, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), h⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  simpa only [Set.ncard_coe_finset, Finset.card_range] using
    (Set.ncard_image_le (f := p.getVert) (Finset.range (p.length + 1)).finite_toSet)

/-- The first visit bounds the index of every later visit to the ball. -/
lemma Good.sparse [Finite V] (g : Good J p) (v : V) (s : ℕ) :
    (vertices p ∩ ball J v s).ncard ≤ 101 + 200 * s := by
  by_cases h : ∃ i ≤ p.length, p.getVert i ∈ ball J v s
  · let i := Nat.find h
    have sub : vertices p ∩ ball J v s ⊆
        (fun k ↦ p.getVert (i + k)) '' (↑(Finset.range (101 + 200 * s)) : Set ℕ) := by
      rintro y ⟨hy, hball⟩
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      have lo : i ≤ j := Nat.find_min' h ⟨hj, hball⟩
      have hi := g _ _ _ lo hj (through_ball (Nat.find_spec h).2 hball)
      exact ⟨j - i, Finset.mem_range.mpr (by omega), congrArg p.getVert (Nat.add_sub_of_le lo)⟩
    refine (Set.ncard_le_ncard sub).trans
      ((Set.ncard_image_le (Finset.range _).finite_toSet).trans ?_)
    rw [Set.ncard_coe_finset, Finset.card_range]
  · have empty : vertices p ∩ ball J v s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨hy, hball⟩
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      exact h ⟨j, hj, hball⟩
    rw [empty, Set.ncard_empty]
    omega

end Short

end VTHam.Exits
