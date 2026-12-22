import VTHam.Join.Step
import VTHam.Join.Components

/-!
# Orientation of the realized insertion

U is the first matching's union of half-columns, C⁺ and D⁻. Its
complement inside the two columns is the other union, C⁻ and D⁺.
Consequently a column sign of +1 denotes C and a sign of -1 denotes D.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph Target
open scoped Classical

variable {V : Type*} [Fintype V] {U D I T P A : Set V} {G F H Q : SimpleGraph V}
    {σ : V → ℝ} {x y : V}

def column (σ : V → ℝ) (U : Set V) (x : V) :=
  if x ∈ U then polarity σ x else -polarity σ x

/-- At each twice-used vertex the two terms cancel. At endpoints of
specified pairs we subtract the incidences of the specified matching.
This gives the column sign on the columns and zero in the interior. -/
theorem Site.through (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H)
    (hq : valency Q = mass P) (qg : Q ≤ G) (side : Cross σ G)
    (e : (endPairs (F ⊔ H ⊔ Q)).Adj x y) (hx : x ∈ U ∪ D) (hy : y ∈ U ∪ D) :
    column σ U x = -column σ U y := by
  let B := F ⊔ H ⊔ Q
  let f (v : V) := polarity σ v * valency F v - polarity σ v * valency H v -
    polarity σ v * valency Q v
  have cross : Cross σ B := side.sub (sup_le (sup_le first.allowed second.allowed) qg)
  have balance : ∑ v ∈ region B x, f v = 0 := by
    simp only [f,sum_sub_distrib]
    rw [component_sum (H := F) cross (le_sup_of_le_left le_sup_left),
      component_sum (H := H) cross (le_sup_of_le_left le_sup_right),
      component_sum (H := Q) cross le_sup_right]
    rfl
  have form (v : V) : f v = polarity σ v *
      (mass U v + mass A v - mass D v - mass (T \ A) v) := by
    unfold f
    rw [first.degree,second.degree,copies_withPairs,copies_other,hq]
    simp only [load]
    ring
  have off (v : V) (hv : v ∉ U ∪ D ∪ T) : f v = 0 := by
    have hn : v ∉ U := fun he => hv (.inl (.inl he))
    have hd : v ∉ D := fun he => hv (.inl (.inr he))
    have ht : v ∉ T := fun he => hv (.inr he)
    have ha : v ∉ A := fun he => ht (sub he)
    simp [form,mass,hn,hd,ht,ha]
  have get (v : V) (hv : v ∈ U ∪ D) : f v = column σ U v := by
    have ht := (h.outer hv).2.1
    have ha : v ∉ A := fun he => ht (sub he)
    rcases hv with h₁ | h₂
    · simp [column,form,mass,ha,ht,h₁,Set.disjoint_left.mp h.channels h₁]
    · simp [column,form,mass,ha,ht,h₂,Set.disjoint_right.mp h.channels h₂]
  have ho := (h.links sub first second hq).opposite e f off balance
  rwa [get x hx,get y hy] at ho

/-- A tip is always an immediate neighbour of its assigned half-column,
so no endpoint pairing can join two tips. -/
theorem Site.tip (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H)
    (hq : valency Q = mass P) (e : (endPairs (F ⊔ H ⊔ Q)).Adj x y)
    (hx : x ∈ T) : (x ∈ A ∧ y ∈ U ∧ F.Adj x y) ∨ (x ∉ A ∧ y ∈ D ∧ H.Adj x y) := by
  have no := Set.disjoint_right.mp h.columns (show x ∈ I ∪ T ∪ P from .inl (.inr hx))
  have links := h.links sub first second hq
  have endAt {z : V} (hz : z ∈ U ∪ D) (edge : (F ⊔ H).Adj x z) : y = z := by
    have a : (F ⊔ H ⊔ Q).Adj x z := .inl edge
    exact links.pair_unique e ⟨e.1,links.end_degree (.inl hz),a.ne,a.reachable⟩
  have hi := Set.disjoint_left.mp h.tips hx
  have hp : x ∉ P := fun hm => Set.disjoint_left.mp h.pairs hm (.inr hx)
  by_cases ha : x ∈ A
  · have pos : 0 < copies (withPairs I A P) x := by
      rw [copies_withPairs]
      simp [load,mass,ha,hi,hp]
    obtain ⟨z,hz,edge⟩ := first.exposed (fun h => no (.inl h)) pos
    rw [endAt (.inl hz) (.inl edge)]
    exact .inl ⟨ha,hz,edge⟩
  · have pos : 0 < copies (channel I (T \ A)) x := by
      rw [copies_other]
      simp [load,mass,ha,hi,hx]
    obtain ⟨z,hz,edge⟩ := second.exposed (fun h => no (.inr h)) pos
    rw [endAt (.inr hz) (.inr edge)]
    exact .inr ⟨ha,hz,edge⟩

end VTHam.Join.Cancel
