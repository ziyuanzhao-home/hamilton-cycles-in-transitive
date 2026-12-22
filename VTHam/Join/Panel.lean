import VTHam.Columns.Junction

/-!
# A fixed group of connections before the straight steps

T consists of ports, X of vertices on the little cycles. Every point
of T ∪ X has a unique continuation. The actual paths live in K. The
certificate also supplies short walks in the graph L obtained by
suppressing the attachments, the extensions and the return paths.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns
open scoped Classical

variable {V X P C : Type*} {K L R H : SimpleGraph V}
    {T E B : Set V} {r : V → ℕ} {c : ℕ} {x y : V}

/-- R consists of the A-pairs over the entire table. It is empty for B.
Neither the straight matchings nor the choice of ordinary bits occurs here. -/
structure Panel (r : V → ℕ) (c : ℕ) (R K L : SimpleGraph V)
    (B T E : Set V) where
  fixed : Segments K B (T ∪ E)
  apart : Disjoint T E
  small : ∀ x, valency L x + mass (T ∪ E) x ≤ 2 * mass B x
  mate : V → V
  stays : ∀ {x}, x ∈ T ∪ E → mate x ∈ T ∪ E
  back : ∀ {x}, x ∈ T ∪ E → mate (mate x) = x
  ne : ∀ {x}, x ∈ T ∪ E → x ≠ mate x
  terminal : ∀ {x}, x ∈ E → mate x ∈ T
  path : ∀ {x}, x ∈ T ∪ E → K.Reachable x (mate x)
  short : ∀ {x}, x ∈ T ∪ E → Hop L x (mate x)
  rise : ∀ {x}, x ∈ T → mate x ∈ T → c ≤ r x + r (mate x)
  gate : ∀ {x y}, x ∈ E → R.Adj x y → y ∈ E ∧ c ≤ r (mate x) + r (mate y)

lemma hop_mono (h : Hop L x y) (sub : L ≤ H) : Hop H x y := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q.mapLe sub, by simpa using hq⟩

namespace Panel

variable (a : Panel r c R K L B T E)

include a in
theorem degree (x : V) : (L.neighborSet x).ncard ≤ 2 := by
  have h := a.small x
  simp only [mass,valency] at h
  split_ifs at h <;> omega

/-- Label the ports and terminals by the types in the straight-run
construction. The labels need not be subtypes or have canonical orders. -/
def junction {D : OrderData P} {F : Turns X C} {v : X → V} {p : P → V}
    (vp : Function.Injective v) (pp : Function.Injective p)
    (ev : range v = E) (tp : range p = T) (cc : D.cap = c)
    (rr : ∀ i, D.rank i = r (p i))
    (pair : ∀ w x, ¬ F.ordinary (F.label x) → R.Adj (v x) (v (F.F w x)))
    (sub : L ≤ H) : Junction D F v p K H B := by
  have ve (x : X) : v x ∈ E := ev ▸ mem_range_self x
  have pt (i : P) : p i ∈ T := tp ▸ mem_range_self i
  have en (x : X) : ∃ i, p i = a.mate (v x) :=
    show a.mate (v x) ∈ range p from tp.symm ▸ a.terminal (ve x)
  choose enter he using en
  let val : X ⊕ P → V := Sum.elim v p
  have turnAt (i : P) : ∃ j, val j = a.mate (p i) := by
    rcases a.stays (.inl (pt i)) with h | h
    · obtain ⟨j,hj⟩ := (show a.mate (p i) ∈ range p from tp.symm ▸ h)
      exact ⟨.inr j,hj⟩
    · obtain ⟨x,hx⟩ := (show a.mate (p i) ∈ range v from ev.symm ▸ h)
      exact ⟨.inl x,hx⟩
  choose turn ht using turnAt
  have one : Function.Injective val := by
    rintro (x|i) (y|j) h
    · exact congrArg Sum.inl (vp h)
    · change v x = p j at h
      exact (Set.disjoint_right.mp a.apart (ve x) (h.symm ▸ pt j)).elim
    · change p i = v y at h
      exact (Set.disjoint_left.mp a.apart (pt i) (h.symm ▸ ve y)).elim
    · exact congrArg Sum.inr (pp h)
  have goes {i j : P} (h : turn i = .inr j) : a.mate (p i) = p j :=
    (ht i).symm.trans (congrArg val h)
  refine ⟨enter,turn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    apply one
    rw [ht,he,a.back (.inr (ve x))]
    rfl
  · intro i x h
    have hx : a.mate (p i) = v x := (ht i).symm.trans (congrArg val h)
    apply pp
    rw [he,← hx,a.back (.inl (pt i))]
  · intro i j h
    apply one
    rw [ht,← goes h,a.back (.inl (pt i))]
    rfl
  · intro i j h
    rintro rfl
    exact a.ne (.inl (pt i)) (goes h).symm
  · intro i j h
    rw [cc,rr,rr,← goes h]
    exact a.rise (pt i) ((goes h).symm ▸ pt j)
  · intro w x hx
    rw [cc,rr,rr,he,he]
    exact (a.gate (ve x) (pair w x hx)).2
  · rw [tp,ev]
    exact a.fixed
  · intro x
    rw [he]
    exact a.path (.inr (ve x))
  · intro i j h
    rw [← goes h]
    exact a.path (.inl (pt i))
  · intro x
    rw [he]
    exact hop_mono (a.short (.inr (ve x))) sub
  · intro i j h
    rw [← goes h]
    exact hop_mono (a.short (.inl (pt i))) sub

end Panel

end VTHam.Join.Cancel
