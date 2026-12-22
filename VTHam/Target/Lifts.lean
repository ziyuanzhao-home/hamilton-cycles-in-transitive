import VTHam.Target.Double
import VTHam.Target.Frozen

/-! # Transferring the frozen data to the selected lifts -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V W : Type*} {G M : SimpleGraph V} {S : Finset V}

lemma Supports.lift (hs : Supports S M) (e : V ↪ W) :
    Supports (S.map e) (M.map e) := by
  intro x y h
  obtain ⟨u,v,huv,rfl,rfl⟩ := (map_adj e M x y).mp h
  exact ⟨(mem_liftSet ..).mpr (hs huv).1, (mem_liftSet ..).mpr (hs huv).2⟩

lemma Matching.lift [Fintype V] [Fintype W] (hm : Matching S M) (e : V ↪ W) :
    Matching (S.map e) (M.map e) := by
  refine ⟨hm.supported.lift e,fun x => ?_⟩
  by_cases hx : x ∈ (M.map e).support
  · rw [support_map] at hx
    obtain ⟨v,_,rfl⟩ := hx
    have h := M.degree_map_apply e v
    simp only [← ncard_neighborSet] at h ⊢
    rw [h, ncard_neighborSet]
    exact hm.degree_le v
  · have h := ((M.map e).degree_eq_zero_iff_notMem_support _).mpr hx
    simp only [← ncard_neighborSet] at h ⊢
    exact h.le.trans (Nat.zero_le _)

lemma side_double (G : SimpleGraph V) : ProperSides G.bipartiteDoubleCover Sum.isLeft := by
  rintro (x | x) (y | y) h <;> first | exact False.elim h | simp

@[simp] lemma side_pick (b : V → Bool) (v : V) : (pickSide b v).isLeft = b v := by
  change (if b v then Sum.inl v else Sum.inr v).isLeft = b v
  cases h : b v <;> rfl

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {X T : Finset V}

lemma lift_disjoint (h : Disjoint X S) (e : V ↪ W) :
    Disjoint (liftDeleted e X) (S.map e) := by
  refine Finset.disjoint_left.mpr fun x hx hs => ?_
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hs
  exact Finset.disjoint_left.mp h ((mem_liftDeleted e X v).mp hx) hv

omit [DecidableEq V] [DecidableEq W] in
lemma onSide_lift (e : V ↪ W) (a : W → Bool) (i : Bool) :
    onSide (T.map e) (M.map e) a i = onSide T M (a ∘ e) i := by
  rw [onSide,onSide,Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h := M.degree_map_apply e v
  simp only [← ncard_neighborSet,Function.comp_apply] at h ⊢
  rw [h]

omit [DecidableEq V] in
lemma onSide_pick (b : V → Bool) (i : Bool) :
    onSide (T.map (pickSide b)) (M.map (pickSide b)) Sum.isLeft i = onSide T M b i := by
  rw [onSide_lift, show Sum.isLeft ∘ pickSide b = b from funext (side_pick b)]

lemma LiftPattern.congr {b c : V → Bool} (hp : LiftPattern G M X b) (hs : Supports S M)
    (he : ∀ v ∈ S, c v = b v) : LiftPattern G M X c := by
  constructor
  · intro h x y e
    rw [he x (hs e).1,he y (hs e).2]
    exact hp.1 h e
  · intro h
    obtain ⟨x,y,hg,hm,hx,hy,ho⟩ := hp.2 h
    refine ⟨x,y,hg,hm,(he x (hs hm).1).trans hx,(he y (hs hm).2).trans hy,?_⟩
    intro v w e hd
    rw [he v (hs e).1,he w (hs e).2]
    exact ho e hd

/-- Once the frozen signs are chosen, all labels on the free vertices
remain available. The equality here is on the lifted sets, so it feeds
directly into the two-copy attachment step. -/
theorem Matching.choose_frozen (hm : Matching S M) (hw : S ⊆ T) (hu : T ⊆ Xᶜ)
    (heven : Even (Xᶜ \ T).card) (hn : ¬G.IsBipartite) (hmark : Marked G X M) :
    ∃ b : V → Bool, ∀ c : V → Bool, (∀ v ∈ T, c v = b v) →
      LiftPattern G M X c ∧
      onSide (T.map (pickSide c)) (M.map (pickSide c)) Sum.isLeft true =
      onSide (T.map (pickSide c)) (M.map (pickSide c)) Sum.isLeft false := by
  obtain ⟨b,hb,hp⟩ := hm.frozen_double hw hu heven hn hmark
  refine ⟨b,fun c hc => ⟨hp.congr hm.supported (fun x h => hc x (hw h)),?_⟩⟩
  have h (i : Bool) : onSide T M c i = onSide T M b i := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hc v hv]
  rw [onSide_pick, onSide_pick, h, h, hb]

end VTHam.Target
