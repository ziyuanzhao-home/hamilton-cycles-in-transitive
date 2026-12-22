import VTHam.Layers.SignedHall

/-!
# A6. Adding external vertices, with distinct copies allowed

The certificate for a cut on U can assign an arbitrary reference value
to each copy. The matching need not respect any pairing used on paper
to certify the signed cost of these reference values.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace VTHam.Layers.Hall

variable {U E : Type*} [Fintype U] [Fintype E]

def adjoin (G : SimpleGraph U) (L : E → U → Prop) : SimpleGraph (U ⊕ E) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inr i, .inl v => L i v
    | .inl u, .inr j => L j u
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u|i) (v|j) h <;> first | exact h | exact (show G.Adj u v from h).symm⟩
  loopless := ⟨by rintro (u|i) h; exact (G.loopless.irrefl u) h; exact h⟩

def toll (W : E → U → ℝ) (Y : E → ℝ) (X : U → ℝ) :=
  ∑ i, ∑ u, W i u * |Y i - X u|

structure Licenses (L : E → U → Prop) (W : E → U → ℝ) : Prop where
  nn : ∀ i u, 0 ≤ W i u
  row : ∀ i, 1 ≤ ∑ u, W i u
  legal : ∀ i u, 0 < W i u → L i u

variable {G : SimpleGraph U} {L : E → U → Prop} {W : E → U → ℝ}
  {σ : U → ℝ} {θ : E → ℝ}

lemma shift (valid : Licenses L W) (side : ∀ i, θ i = 1 ∨ θ i = -1)
    (opp : ∀ i u, L i u → θ i = -σ u)
    {F : U ⊕ E → ℝ} (inc : Increasing (adjoin G L) (Sum.elim σ θ) F) (Y : E → ℝ) :
    (∑ i, θ i * F (.inr i)) ≤ ∑ i, θ i * Y i + toll W Y (F ∘ Sum.inl) := by
  unfold toll
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let z := θ i * F (.inr i) - θ i * Y i
  change _ ≤ _ + ∑ u, W i u * |Y i - F (.inl u)|
  rw [add_comm,← sub_le_iff_le_add]
  change z ≤ _
  rcases le_total z 0 with neg|pos
  · exact neg.trans (sum_nonneg fun u _ => mul_nonneg (valid.nn _ _) (abs_nonneg _))
  refine (le_mul_of_one_le_left pos (valid.row i)).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun u _ => ?_
  rcases (valid.nn i u).eq_or_lt with zero|wt
  · simp [← zero]
  have ok := valid.legal i u wt
  apply mul_le_mul_of_nonneg_left _ wt.le
  unfold z
  rcases side i with a|a
  · have h := inc (x := .inr i) (y := .inl u) ok a
    rw [a]
    linarith only [h,neg_le_abs (Y i - F (.inl u))]
  · have one : σ u = 1 := by linarith only [opp i u ok,a]
    have h := inc (x := .inl u) (y := .inr i) ok one
    rw [a]
    linarith only [h,le_abs_self (Y i - F (.inl u))]

/-- It suffices to price the reference assignment for each increasing
internal cut. No injectivity or separation between distinct copies is assumed. -/
theorem with_copies (inner : ∀ u, σ u = 1 ∨ σ u = -1)
    (cross : ∀ ⦃u v⦄, G.Adj u v → σ u = -σ v)
    (outer : ∀ i, θ i = 1 ∨ θ i = -1)
    (opp : ∀ i u, L i u → θ i = -σ u)
    (bal : (∑ u, σ u) + (∑ i, θ i) = 0)
    (valid : Licenses L W)
    (pay : ∀ X : U → ℝ, (∀ u, X u = 0 ∨ X u = 1) → Increasing G σ X →
      ∃ Y : E → ℝ, (∑ u, σ u * X u) + (∑ i, θ i * Y i) + toll W Y X ≤ 0) :
    ∃ m : (adjoin G L).Subgraph, m.IsPerfectMatching := by
  refine matching (σ := Sum.elim σ θ) ?_ ?_ ?_ ?_
  · exact fun x => Sum.rec inner outer x
  · rintro (u|i) (v|j) h
    · exact cross h
    · change σ u = -θ j
      rw [opp j u h,neg_neg]
    · exact opp i v h
    · exact False.elim h
  · rw [Fintype.sum_sum_type]
    exact bal
  · intro F bin inc
    have incU : Increasing G σ (F ∘ Sum.inl) := by
      intro x y h sx
      exact inc (x := .inl x) (y := .inl y) h sx
    obtain ⟨Y,paid⟩ := pay (F ∘ Sum.inl) (fun u => bin (.inl u)) incU
    have loss := shift valid outer opp inc Y
    rw [Fintype.sum_sum_type]
    change (∑ u, σ u * (F ∘ Sum.inl) u) + (∑ i, θ i * F (.inr i)) ≤ 0
    linarith only [paid,loss]

end VTHam.Layers.Hall
