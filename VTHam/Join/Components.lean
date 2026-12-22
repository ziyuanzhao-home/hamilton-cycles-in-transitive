import VTHam.Join.Links

/-! # Local balance along an endpoint-to-endpoint link -/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph Target
open scoped Classical

variable {V : Type*} [Fintype V] {F H B : SimpleGraph V} {U I : Set V}
    {σ : V → ℝ} {x y z : V}

def polarity (σ : V → ℝ) (v : V) : ℤ := if σ v = 1 then 1 else -1

def region (B : SimpleGraph V) (x : V) := univ.filter (B.Reachable x)

@[simp] lemma mem_region : y ∈ region B x ↔ B.Reachable x y := by simp [region]

/-- All incident edges of H remain inside a component of its supergraph.
Consequently the signed degree sum of H vanishes on each such component. -/
lemma component_sum (h : Cross σ B) (le : H ≤ B) (x : V) :
    (∑ v ∈ region B x, polarity σ v * valency H v) = 0 := by
  let A := region B x
  let f (v w : V) := if H.Adj v w then polarity σ v else 0
  have value (v : V) (hv : v ∈ A) :
      polarity σ v * valency H v = ∑ w ∈ A, f v w := by
    rw [← row,mul_sum]
    symm
    refine (sum_subset (subset_univ A) ?_).trans ?_
    · intro w _ hw
      have hn : ¬H.Adj v w := fun e => hw (mem_region.mpr
        ((mem_region.mp hv).trans (le e).reachable))
      simp [f,hn]
    · exact sum_congr rfl fun w _ => by simp [mul_ite,f]
  have sym (v w : V) : f v w = -f w v := by
    by_cases e : H.Adj v w
    · by_cases hs : σ v = 1
      · simp [f,polarity,e,e.symm,hs,(h (le e)).mp hs]
      · simp [f,polarity,e,e.symm,hs,(h (le e.symm)).mpr hs]
    · simp [f,e,show ¬H.Adj w v from fun h => e h.symm]
  have he : (∑ v ∈ A, ∑ w ∈ A, f v w) = -(∑ v ∈ A, ∑ w ∈ A, f v w) := by
    simp only [← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => sym w v
  rw [sum_congr rfl value]
  omega

lemma Links.end_degree (h : Links B U I) (hx : x ∈ U) : B.degree x = 1 := by
  have hh := h.degree_end hx
  rw [valency,ncard_neighborSet] at hh
  omega

lemma Links.pair_unique (h : Links B U I)
    (e : (endPairs B).Adj x y) (f : (endPairs B).Adj x z) : y = z := by
  have hc : ((endPairs B).neighborSet x).ncard ≤ 1 := by
    have hh := congrFun h.paired x
    simp only [valency,mass] at hh
    split at hh <;> omega
  exact Set.ncard_le_one_iff_subsingleton.mp hc e f

lemma Links.pair_members (h : Links B U I) (e : (endPairs B).Adj x y) :
    x ∈ U ∧ y ∈ U := by
  have left {a b : V} (f : (endPairs B).Adj a b) : a ∈ U := by
    by_contra hn
    have hd := (f : (endPairs B).Adj a b).degree_pos_left
    have he := congrFun h.paired a
    simp [valency,mass,hn] at he
    omega
  exact ⟨left e,left e.symm⟩

/-- Any additive quantity supported on the endpoints and summing to zero
on each component takes opposite values on the paired endpoints. -/
lemma Links.opposite (h : Links B U I) (e : (endPairs B).Adj x y)
    (f : V → ℤ) (outside : ∀ v ∉ U, f v = 0) (zero : ∑ v ∈ region B x, f v = 0) :
    f x = -f y := by
  have sub : ({x,y} : Finset V) ⊆ region B x := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_region.mpr .rfl
    · rw [mem_singleton.mp hv]
      exact mem_region.mpr e.2.2.2
  have eq : ∑ v ∈ ({x,y} : Finset V), f v = ∑ v ∈ region B x, f v := by
    refine sum_subset sub fun v hv hout => outside v ?_
    intro hu
    have hn : x ≠ v := fun he => hout (by simp [he])
    have he : (endPairs B).Adj x v := ⟨e.1,h.end_degree hu,hn,mem_region.mp hv⟩
    exact hout (by simp [h.pair_unique e he])
  rw [sum_insert (by simpa using e.ne),sum_singleton,zero] at eq
  omega

end VTHam.Join.Cancel
