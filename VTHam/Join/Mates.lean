import VTHam.Join.Unpaired

/-!
# The canonical involution of a matching

Outside the support the map fixes every point, which is convenient
when appending an attachment to one end of an insertion.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Target
open scoped Classical

variable {V : Type*} {K : SimpleGraph V} {E I : Set V} {x y z : V}

def otherEnd (K : SimpleGraph V) (x : V) : V :=
  if h : ∃ y, K.Adj x y then h.choose else x

lemma otherEnd_adj (d : valency K = mass E) (hx : x ∈ E) :
    K.Adj x (otherEnd K x) := by
  have hs := congrFun d x
  simp only [valency,mass,hx,ite_true] at hs
  have hn : (K.neighborSet x).ncard = 1 := by omega
  have he : ∃ y, K.Adj x y := Set.nonempty_of_ncard_ne_zero (by omega : (K.neighborSet x).ncard ≠ 0)
  unfold otherEnd
  rw [dite_eq_left he]
  exact he.choose_spec

variable [Fintype V]

lemma otherEnd_unique (d : valency K = mass E) (e : K.Adj x y) : otherEnd K x = y := by
  have one : (K.neighborSet x).ncard ≤ 1 := by
    have hs := congrFun d x
    simp only [valency,mass] at hs
    split at hs <;> omega
  have he : ∃ y, K.Adj x y := ⟨y,e⟩
  unfold otherEnd
  rw [dite_eq_left he]
  exact Set.ncard_le_one_iff_subsingleton.mp one he.choose_spec e

lemma otherEnd_back (d : valency K = mass E) : Function.Involutive (otherEnd K) := by
  intro x
  by_cases hx : ∃ y, K.Adj x y
  · obtain ⟨y,e⟩ := hx
    rw [otherEnd_unique d e,otherEnd_unique d e.symm]
  · simp [otherEnd,hx]

lemma vertex_of_mass (d : valency K = mass E) (e : K.Adj x y) : x ∈ E := by
  have h := valency_pos e
  by_contra hn
  simp [d,mass,hn] at h

lemma otherEnd_fixed (d : valency K = mass E) (hx : x ∉ E) : otherEnd K x = x := by
  have hn : ¬∃ y, K.Adj x y := by
    rintro ⟨y,e⟩
    exact hx (vertex_of_mass d e)
  simp [otherEnd,hn]

lemma otherEnd_stays (d : valency K = mass E) (hx : x ∈ E) : otherEnd K x ∈ E :=
  vertex_of_mass d (otherEnd_adj d hx).symm

/-- If all edges meet E, no pair of endpoints is farther than two
physical edges apart. This applies before putting back the A-pairs. -/
lemma Links.two (h : Links K E I)
    (touch : ∀ ⦃x y⦄, K.Adj x y → x ∈ E ∨ y ∈ E)
    (e : (endPairs K).Adj x y) : ∃ p : K.Walk x y, p.length ≤ 2 := by
  obtain ⟨hx,hy⟩ := h.pair_members e
  have hn : 0 < K.degree x := by rw [h.end_degree hx]; exact Nat.one_pos
  obtain ⟨z,hz⟩ := K.degree_pos_iff_exists_adj x |>.mp hn
  by_cases he : z ∈ E
  · have eq := h.pair_unique e ⟨e.1,h.end_degree he,hz.ne,hz.reachable⟩
    subst y
    exact ⟨.cons hz .nil,by simp⟩
  have hi : z ∈ I := by
    by_contra no
    have := valency_pos hz.symm
    rw [h.degree_other he no] at this
    omega
  have cardinal : (K.neighborSet z).ncard = 2 := by
    have hh := h.degree_inside hi
    unfold valency at hh
    omega
  have next : ∃ w, K.Adj z w ∧ w ≠ x := by
    by_contra! none
    have sub : K.neighborSet z ⊆ {x} := fun w hw => none w hw
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton,cardinal] at this
    omega
  obtain ⟨w,hz',hw⟩ := next
  have hw' : w ∈ E := (touch hz').resolve_left he
  have eq := h.pair_unique e ⟨e.1,h.end_degree hw',Ne.symm hw,hz.reachable.trans hz'.reachable⟩
  subst y
  exact ⟨.cons hz (.cons hz' .nil),by simp⟩

end VTHam.Join.Cancel
