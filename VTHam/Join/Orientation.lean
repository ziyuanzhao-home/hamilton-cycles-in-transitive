import VTHam.Layers.Paper

/-!
# Balancing orientations of a finite multigraph

No incidence pairing is chosen in advance. If two nonzero columns meet
at v, orient them as a two-edge path through v and replace the path by
one arc. Expand the arc again after balancing the smaller system.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Finset
open scoped Classical

variable {V I : Type*}

def pin (x v : V) : ℤ := if x = v then 1 else 0

def Arc (d : V → ℤ) : Prop := ∃ x y : V, ∀ v, d v = pin x v - pin y v

def twist (p : Bool) (x : ℤ) := if p then x else -x

lemma twist_add (p : Bool) (x y : ℤ) : twist p (x+y) = twist p x + twist p y := by
  cases p <;> simp [twist,add_comm]

lemma twist_twice (p q : Bool) (x : ℤ) : twist p (twist q x) = twist (p == q) x := by
  cases p <;> cases q <;> simp [twist]

lemma Arc.reverse {d : V → ℤ} (hd : Arc d) : Arc (fun v => -d v) := by
  obtain ⟨x,y,h⟩ := hd
  exact ⟨y,x,fun v => by simp only [h,neg_sub]⟩

lemma Arc.unit {d : V → ℤ} (hd : Arc d) (v : V) : -1 ≤ d v ∧ d v ≤ 1 := by
  obtain ⟨x,y,h⟩ := hd
  rw [h,pin,pin]
  split <;> split <;> omega

private lemma inward {d : V → ℤ} (hd : Arc d) {v : V} (hv : d v ≠ 0) :
    ∃ (p : Bool) (x : V), ∀ w, twist p (d w) = pin x w - pin v w := by
  obtain ⟨x,y,h⟩ := hd
  by_cases hy : y = v
  · exact ⟨true,x,fun w => by rw [← hy]; exact h w⟩
  have hx : x = v := by
    by_contra hx
    exact hv (by simp [h,pin,hx,hy])
  exact ⟨false,y,fun w => by rw [← hx]; simp [twist,h]⟩

private lemma merge {d e : V → ℤ} (hd : Arc d) (he : Arc e)
    {v : V} (h : d v ≠ 0) (g : e v ≠ 0) :
    ∃ p q, Arc (fun w => twist p (d w) + twist q (e w)) := by
  obtain ⟨p,x,hx⟩ := inward hd h
  obtain ⟨q,y,hy⟩ := inward he g
  refine ⟨p,!q,x,y,fun w => ?_⟩
  have hn : twist (!q) (e w) = -twist q (e w) := by cases q <;> simp [twist]
  simp only [hn,hx,hy]
  omega

theorem orient (s : Finset I) (d : I → V → ℤ) (hd : ∀ i ∈ s, Arc (d i)) :
    ∃ p : I → Bool, ∀ v, let z := ∑ i ∈ s, twist (p i) (d i v); -1 ≤ z ∧ z ≤ 1 := by
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    by_cases meet : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ v, d i v ≠ 0 ∧ d j v ≠ 0
    · obtain ⟨i,hi,j,hj,hij,v,hvi,hvj⟩ := meet
      obtain ⟨a,b,hpair⟩ := merge (hd i hi) (hd j hj) hvi hvj
      let d' (l : I) (x : V) := if l = i then twist a (d i x) + twist b (d j x) else d l x
      have hd' : ∀ l ∈ s.erase j, Arc (d' l) := by
        intro l hl
        by_cases e : l = i
        · subst l
          simpa only [d', ite_true] using hpair
        · simpa only [d', ite_eq_right e] using hd l (mem_erase.mp hl).2
      obtain ⟨p,hp⟩ := ih _ (erase_ssubset hj) d' hd'
      let q (l : I) := if l = i then p i == a else if l = j then p i == b else p l
      have hi' := mem_erase.mpr ⟨hij,hi⟩
      refine ⟨q,fun x => ?_⟩
      have heq : ∑ l ∈ s, twist (q l) (d l x) = ∑ l ∈ s.erase j, twist (p l) (d' l x) := by
        rw [← sum_erase_add _ _ hj, ← sum_erase_add _ _ hi', ← sum_erase_add _ _ hi']
        have hmid : ∑ l ∈ (s.erase j).erase i, twist (q l) (d l x) =
            ∑ l ∈ (s.erase j).erase i, twist (p l) (d' l x) := by
          refine sum_congr rfl fun l hl => ?_
          have hne := (mem_erase.mp hl).1
          have hne' := (mem_erase.mp (mem_erase.mp hl).2).1
          simp only [q,d',ite_eq_right hne,ite_eq_right hne']
        rw [hmid]
        simp [q,d',hij.symm,twist_add,twist_twice,add_assoc]
      simpa only [heq] using hp x
    · refine ⟨fun _ => true,fun v => ?_⟩
      change -1 ≤ ∑ i ∈ s, d i v ∧ (∑ i ∈ s, d i v) ≤ 1
      by_cases h : ∃ i ∈ s, d i v ≠ 0
      · obtain ⟨i,hi,hv⟩ := h
        rw [sum_eq_single_of_mem i hi]
        · exact (hd i hi).unit v
        · exact fun j hj hji => Classical.byContradiction fun hjv => meet ⟨j,hj,i,hi,hji,v,hjv,hv⟩
      · push Not at h
        rw [sum_eq_zero (fun i hi => h i hi)]
        omega

/-- Each side of the split receives one unit at vertices of demand two,
and exactly one of the sides receives the unit at a vertex of demand one. -/
theorem half (s : Finset I) (d : I → V → ℤ) (hd : ∀ i ∈ s, Arc (d i)) :
    ∃ p : I → Bool, ∀ v, let z := 2 * ∑ i ∈ s, (if p i then d i v else 0) - ∑ i ∈ s, d i v; -1 ≤ z ∧ z ≤ 1 := by
  obtain ⟨p,hp⟩ := orient s d hd
  refine ⟨p,fun v => ?_⟩
  have heq : 2 * ∑ i ∈ s, (if p i then d i v else 0) - ∑ i ∈ s, d i v =
      ∑ i ∈ s, twist (p i) (d i v) := by
    rw [two_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases e : p i <;> simp [twist]
  simpa only [heq] using hp v

end VTHam.Join.Cancel
