import VTHam.Target.Balance

/-! # Choosing sides for the frozen vertices in Section A4 -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G M : SimpleGraph V} {S : Finset V}

/-- The weighted number of frozen copies on one side. -/
def onSide (W : Finset V) (M : SimpleGraph V) (b : V → Bool) (i : Bool) : ℕ :=
  ∑ v ∈ W, if b v = i then 2 - M.degree v else 0

lemma Matching.properSides (hm : Matching S M) : ∃ b, ProperSides M b := by
  have ht : M.IsAcyclic := by
    intro v p hp
    have hle := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset v)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support, ncard_neighborSet] at hle
    exact (by omega : ¬2 ≤ 1) (hle.trans (hm.degree_le v))
  exact bipartite_iff_properSides.mp ht.isBipartite

lemma Matching.neighbor_unique (hm : Matching S M) {x y z : V}
    (e : M.Adj x y) (f : M.Adj x z) : y = z := by
  have hs : (M.neighborSet x).ncard ≤ 1 := by rw [ncard_neighborSet]; exact hm.degree_le x
  exact Set.ncard_le_one_iff_subsingleton.mp hs e f

variable [DecidableEq V] {W X : Finset V}

/-- If the original graph is bipartite, the free vertices already contribute
equal demands. Consequently so do the fixed frozen vertices. -/
lemma Balanced.frozen (hb : Balanced G X M) (hs : Supports S M)
    (hw : S ⊆ W) (hu : W ⊆ Xᶜ)
    {b : V → Bool} (hp : ProperSides G b)
    (hfree : ((Xᶜ \ W).filter fun v => b v = true).card =
      ((Xᶜ \ W).filter fun v => b v = false).card) :
    onSide W M b true = onSide W M b false := by
  have h (i : Bool) :
      Demand X M b i = ((Xᶜ \ W).filter fun v => b v = i).card * 2 + onSide W M b i := by
    unfold Demand onSide
    rw [← Finset.sum_sdiff hu]
    congr 1
    calc
      _ = ∑ v ∈ Xᶜ \ W, if b v = i then (2 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have he : v ∉ S := fun hm => (Finset.mem_sdiff.mp hv).2 (hw hm)
        rw [hs.degree_zero he, Nat.sub_zero]
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have he := hb b hp
  rw [h, h, hfree] at he
  exact Nat.add_left_cancel he

private def unmatched (W : Finset V) (M : SimpleGraph V) :=
  W.filter fun v => M.degree v = 0

omit [DecidableEq V] in
private lemma unmatched_card (hm : Matching S M) (hw : S ⊆ W) :
    (unmatched W M).card + 2 * M.edgeFinset.card = W.card := by
  have hd : ∑ v ∈ W, M.degree v = ∑ v, M.degree v :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ hn =>
      hm.supported.degree_zero fun hv => hn (hw hv)
  have hsum : (∑ v ∈ W, ((if M.degree v = 0 then 1 else 0) + M.degree v)) = ∑ _ ∈ W, 1 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have := hm.degree_le v
    split <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_boole, hd, M.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum
  simpa only [unmatched, Nat.cast_id] using hsum

private def paint (W T : Finset V) (M : SimpleGraph V) (b : V → Bool) (v : V) :=
  if v ∈ unmatched W M then decide (v ∈ T) else b v

private lemma paint_count (hm : Matching S M) (hw : S ⊆ W) (T : Finset V)
    (b : V → Bool) (i : Bool) :
    onSide W M (paint W T M b) i = (∑ v ∈ colorSide b i, M.degree v) +
      ((unmatched W M).filter fun v => decide (v ∈ T) = i).card * 2 := by
  have hd : ∑ v ∈ W, (if b v = i then M.degree v else 0) =
      ∑ v ∈ colorSide b i, M.degree v := by
    rw [colorSide, Finset.sum_filter]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hn => ?_
    have he : v ∉ S := fun h => hn (hw h)
    simp [hm.supported.degree_zero he]
  have hcount : (∑ v ∈ unmatched W M, if decide (v ∈ T) = i then 2 else 0) =
      ((unmatched W M).filter fun v => decide (v ∈ T) = i).card * 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [← hd, ← hcount, unmatched, Finset.sum_filter, ← Finset.sum_add_distrib, onSide]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hdv := hm.degree_le v
  by_cases h : M.degree v = 0
  · simp [paint, unmatched, hv, h]
  · have h' : M.degree v = 1 := by omega
    simp [paint, unmatched, h']

/-- First color all matching pairs properly, and split the unpaired
vertices as evenly as possible. The only possible difference is two. -/
private lemma near_balance (hm : Matching S M) (hw : S ⊆ W) :
    ∃ b, ProperSides M b ∧ onSide W M b false =
      onSide W M b true + 2 * ((unmatched W M).card % 2) := by
  obtain ⟨b,hb⟩ := hm.properSides
  let U := unmatched W M
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (Nat.div_le_self U.card 2)
  have hc (v : V) (hv : 0 < M.degree v) : paint W T M b v = b v := by
    simp [paint,unmatched,hv.ne']
  have hpos : (U.filter fun v => decide (v ∈ T) = true) = T := by
    ext v
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hT h,h⟩⟩
  have hneg : (U.filter fun v => decide (v ∈ T) = false) = U \ T := by
    ext v
    simp
  refine ⟨paint W T M b,?_,?_⟩
  · intro x y e
    rw [hc _ e.degree_pos_left, hc _ e.degree_pos_right]
    exact hb e
  · rw [paint_count hm hw, paint_count hm hw, hb.degree_sums]
    change _ + (U.filter fun v => decide (v ∈ T) = false).card * 2 =
      _ + (U.filter fun v => decide (v ∈ T) = true).card * 2 + 2 * (U.card % 2)
    rw [hpos,hneg,Finset.card_sdiff_of_subset hT,ht]
    omega

private lemma change_one {v : V} {b : V → Bool} (hv : v ∈ W) (hd : M.degree v = 1)
    (hc : b v = false) (h : onSide W M b false = onSide W M b true + 2) :
    onSide W M (Function.update b v true) true =
      onSide W M (Function.update b v true) false := by
  have hsum (i : Bool) (f : V → Bool) :
      onSide W M f i = onSide (W.erase v) M f i + (if f v = i then 1 else 0) := by
    unfold onSide
    rw [← Finset.sum_erase_add _ _ hv, hd]
  have he (i : Bool) :
      onSide (W.erase v) M (Function.update b v true) i = onSide (W.erase v) M b i := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]
  rw [hsum, hsum, he, he]
  rw [hsum, hsum] at h
  simp [hc] at h ⊢
  omega

/-- The marked edge is the only possible same-side pair. Both endpoints
of that edge are on the true side, and the edge belongs to the host. -/
def LiftPattern (G M : SimpleGraph V) (X : Finset V) (b : V → Bool) : Prop :=
  (Even Xᶜ.card → ProperSides M b) ∧
  (Odd Xᶜ.card → ∃ u v, G.Adj u v ∧ M.Adj u v ∧ b u = true ∧ b v = true ∧
    ∀ ⦃x y⦄, M.Adj x y → s(x,y) ≠ s(u,v) → b x ≠ b y)

/-- Choose one lift for every frozen vertex in the double cover. The
unchosen free groups contribute an even number of original vertices. -/
theorem Matching.frozen_double (hm : Matching S M) (hw : S ⊆ W) (hu : W ⊆ Xᶜ)
    (heven : Even (Xᶜ \ W).card) (hn : ¬G.IsBipartite) (hmark : Marked G X M) :
    ∃ b, onSide W M b true = onSide W M b false ∧ LiftPattern G M X b := by
  obtain ⟨b,hb,hnear⟩ := near_balance hm hw
  have hcount := unmatched_card hm hw
  have hcover := Finset.card_sdiff_add_card_eq_card hu
  obtain ⟨n,he⟩ := heven
  by_cases hodd : Odd Xᶜ.card
  · have hmod : (unmatched W M).card % 2 = 1 := by
      have := Nat.odd_iff.mp hodd
      omega
    rw [hmod, Nat.mul_one] at hnear
    obtain ⟨a,d,hg,hm'⟩ := hmark (mt bipartite_iff_properSides.mpr hn) hodd
    have hor : ∃ u v, G.Adj u v ∧ M.Adj u v ∧ b u = false ∧ b v = true := by
      have hne := hb hm'
      cases ha : b a <;> cases hd : b d
      · exact (hne (ha.trans hd.symm)).elim
      · exact ⟨a,d,hg,hm',ha,hd⟩
      · exact ⟨d,a,hg.symm,hm'.symm,hd,ha⟩
      · exact (hne (ha.trans hd.symm)).elim
    obtain ⟨u,v,huv,e,hf,ht⟩ := hor
    have hdu : M.degree u = 1 := Nat.le_antisymm (hm.degree_le u) e.degree_pos_left
    refine ⟨Function.update b u true,change_one (hw (hm.supported e).1) hdu hf hnear,
      fun hn' => (Nat.not_even_iff_odd.mpr hodd hn').elim,fun _ =>
        ⟨u,v,huv,e,Function.update_self ..,?_,?_⟩⟩
    · rw [Function.update_of_ne e.ne', ht]
    · intro x y hxy hdiff
      have hx : x ≠ u := by
        rintro rfl
        exact hdiff (by rw [hm.neighbor_unique hxy e])
      have hy : y ≠ u := by
        rintro rfl
        exact hdiff (by rw [hm.neighbor_unique hxy.symm e, Sym2.eq_swap])
      rw [Function.update_of_ne hx, Function.update_of_ne hy]
      exact hb hxy
  · have hmod : (unmatched W M).card % 2 = 0 := by
      have := Nat.not_odd_iff.mp hodd
      omega
    rw [hmod, Nat.mul_zero, Nat.add_zero] at hnear
    exact ⟨b,hnear.symm,fun _ => hb,fun ho => (hodd ho).elim⟩

end VTHam.Target
