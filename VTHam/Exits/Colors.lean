import Chvatal.LocalLemma.Sampling
import Chvatal.Thinning.Tails
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-!
A two-colouring needed only in the induced graph from which a switch
packet is extracted. The lower-tail bound and the local lemma use
the finite probability space of the CFS development.
-/

namespace VTHam.Exits

open Chvatal.LocalLemma SimpleGraph Finset
open scoped Classical
noncomputable section

universe u
variable {V : Type u} [Fintype V]

private def fair (V : Type u) : ProductLaw (fun _ : V ↦ Bool) where
  mass _ _ := 1 / 2
  nonneg _ _ := by norm_num
  total _ := by norm_num [Fintype.sum_bool]

private def hits (S : Finset V) (b : Bool) (c : V → Bool) :=
  (S.filter fun x ↦ c x = b).card

private def few (S : Finset V) (b : Bool) : Set (V → Bool) :=
  {c | 8 * hits S b c < S.card}

omit [Fintype V] in
private lemma few_depends (S : Finset V) (b : Bool) : Depends (few S b) S := by
  intro c d eq
  have h : hits S b c = hits S b d := by
    unfold hits
    exact congrArg Finset.card (filter_congr fun x hx ↦ by rw [eq x hx])
  change 8 * hits S b c < S.card ↔ 8 * hits S b d < S.card
  rw [h]

private lemma few_tail (S : Finset V) (b : Bool) :
    (fair V).law.prob (few S b) ≤ Real.exp (-2 * (1 / 16) * S.card) := by
  let f (x : V) (a : Bool) : ℝ := if x ∈ S ∧ a = b then 1 else 0
  have hf (x a) : 0 ≤ f x a := by unfold f; split <;> norm_num
  have hf' (x a) : f x a ≤ 1 := by unfold f; split <;> norm_num
  have sum (c : V → Bool) : ∑ x, f x (c x) = (hits S b c : ℝ) := by
    unfold f hits
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have he : univ.filter (fun x ↦ x ∈ S ∧ c x = b) = S.filter fun x ↦ c x = b := by
      ext
      simp
    rw [he]
  have mean : (fair V).mean f = (S.card : ℝ) / 2 := by
    have h (x : V) :
        (∑ a, (fair V).mass x a * f x a) = if x ∈ S then (1 : ℝ) / 2 else 0 := by
      cases b <;> by_cases h : x ∈ S <;> simp [f, fair, h]
    unfold ProductLaw.mean
    rw [sum_congr rfl (fun x _ ↦ h x), ← sum_filter, sum_const, nsmul_eq_mul]
    have he : univ.filter (fun x ↦ x ∈ S) = S := by ext; simp
    rw [he]
    ring
  have hbound (c) (hc : c ∈ few S b) :
      -(S.card : ℝ) / 8 ≤ -1 * ∑ x, f x (c x) := by
    rw [sum]
    have hc' : (8 : ℝ) * hits S b c < S.card := by
      exact_mod_cast (show 8 * hits S b c < S.card from hc)
    linarith
  refine ((fair V).tilted_bound f hf hf' _ _ _ hbound).trans (Real.exp_le_exp.mpr ?_)
  rw [mean]
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 1]
  linarith [mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg (α := ℝ) S.card)]

/-- At least one eighth of every neighbourhood gets each colour. The
minimum degree can be chosen after the fixed upper/lower degree ratio. -/
theorem two_colors :
    ∃ m : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {d q : ℕ},
      m ≤ q → 8192 * d ≤ q →
      (∀ x, q ≤ (G.neighborSet x).ncard) →
      (∀ x, (G.neighborSet x).ncard ≤ d * q) →
      ∃ c : V → Bool, ∀ x b,
        q ≤ 8 * (G.neighborSet x ∩ {y | c y = b}).ncard := by
  obtain ⟨m, hm⟩ := sampling (show (0 : ℝ) < 1 / 16 by norm_num)
  refine ⟨m, ?_⟩
  intro V inst G d q hq hd lo hi
  let B (x : V) := (G.neighborSet x).toFinset
  have card (x : V) : (B x).card = (G.neighborSet x).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  let scope (i : V × Bool) := B i.1
  let len (i : V × Bool) := (scope i).card
  let bad (i : V × Bool) := few (scope i) i.2
  have low (i) : q ≤ len i := (lo i.1).trans (card _).ge
  have cnt (x : V) (r : ℕ) :
      (((testsAt scope x).filter fun i ↦ len i = r).card : ℝ) ≤
        Real.exp (1 / 16 * r / 2) := by
    let S := (testsAt scope x).filter fun i ↦ len i = r
    by_cases hs : S.Nonempty
    · obtain ⟨i, hi'⟩ := hs
      have qr : q ≤ r := (low i).trans_eq (mem_filter.mp hi').2
      have sub : S ⊆ B x ×ˢ (univ : Finset Bool) := by
        intro a ha
        have mem : x ∈ scope a := (mem_filter.mp (mem_filter.mp ha).1).2
        have he : G.Adj a.1 x := Set.mem_toFinset.mp mem
        exact mem_product.mpr ⟨Set.mem_toFinset.mpr he.symm, mem_univ _⟩
      have hcard : S.card ≤ d * q * 2 := by
        refine (card_le_card sub).trans ?_
        rw [card_product, card, card_univ, Fintype.card_bool]
        exact Nat.mul_le_mul_right 2 (hi x)
      have hr : d * q * 2 * 4096 ≤ r ^ 2 := by
        calc
          _ = 8192 * d * q := by ring
          _ ≤ r * r := Nat.mul_le_mul (hd.trans qr) qr
          _ = r ^ 2 := (sq _).symm
      have hh : (S.card : ℝ) * 4096 ≤ (r : ℝ) ^ 2 := by
        exact_mod_cast (Nat.mul_le_mul_right 4096 hcard).trans hr
      have ht : (r : ℝ) / 64 ≤ Real.exp (r / 64) := by
        linarith [Real.add_one_le_exp ((r : ℝ) / 64)]
      have he : Real.exp (1 / 16 * r / 2) = Real.exp (r / 64) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [he]
      exact (show (S.card : ℝ) ≤ (r / 64 : ℝ) ^ 2 from by linarith).trans
        (pow_le_pow_left₀ (by positivity) ht 2)
    · have h : S.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hs)
      change (S.card : ℝ) ≤ _
      rw [h, Nat.cast_zero]
      exact (Real.exp_pos _).le
  obtain ⟨_, c, hc⟩ := hm (fair V) bad scope len
    (fun _ ↦ few_depends _ _) (fun i ↦ hq.trans (low i))
    (fun i ↦ by unfold len; omega) (fun _ ↦ few_tail _ _) cnt
  refine ⟨c, fun x b ↦ ?_⟩
  have h : (B x).card ≤ 8 * hits (B x) b c := le_of_not_gt (hc (x,b))
  have eq : hits (B x) b c = (G.neighborSet x ∩ {y | c y = b}).ncard := by
    unfold hits
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp [B]
  rw [eq, card] at h
  exact (lo x).trans h

end
end VTHam.Exits
