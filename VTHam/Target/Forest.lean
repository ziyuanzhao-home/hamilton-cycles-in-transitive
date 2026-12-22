import VTHam.Target.Statement

/-!
# Replacing the paths of a prescribed linear forest by a matching

A nontrivial component is a tree with precisely two degree-one vertices.
The proof uses the degree sum, so no orientation or order on a path is needed.
-/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

lemma Supports.mem_of_degree_pos {S : Finset V} {P : SimpleGraph V}
    (hs : Supports S P) {v : V} (hv : 0 < P.degree v) : v ∈ S := by
  obtain ⟨w, h⟩ := (P.degree_pos_iff_exists_adj v).mp hv
  exact (hs h).1

lemma Supports.degree_zero {S : Finset V} {P : SimpleGraph V}
    (hs : Supports S P) {v : V} (hv : v ∉ S) : P.degree v = 0 :=
  Nat.eq_zero_of_not_pos fun h => hv (hs.mem_of_degree_pos h)

private lemma tree_ends [Nontrivial V] {T : SimpleGraph V} (ht : T.IsTree)
    (hmax : ∀ v, T.degree v ≤ 2) :
    ∃ a b, a ≠ b ∧ T.degree a = 1 ∧ T.degree b = 1 ∧
      ∀ w, T.degree w = 1 → w = a ∨ w = b := by
  let L := Finset.univ.filter fun v => T.degree v = 1
  have hsum : ∑ v, (T.degree v + if T.degree v = 1 then 1 else 0) = ∑ _ : V, 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hlo := ht.preconnected.degree_pos_of_nontrivial v
    have hhi := hmax v
    split <;> omega
  have hcard : L.card = 2 := by
    rw [Finset.sum_add_distrib, T.sum_degrees_eq_twice_card_edges,
      Finset.sum_boole, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have he := ht.card_edgeFinset
    dsimp [L]
    simp only [Nat.cast_id] at hsum
    omega
  obtain ⟨a, b, hab, ha, hb⟩ := ht.exists_ne_and_degree_eq_one
  have hL : ({a,b} : Finset V) = L := by
    refine Finset.eq_of_subset_of_card_le ?_ (by simp [hcard, hab])
    simp [Finset.insert_subset_iff, L, ha, hb]
  refine ⟨a, b, hab, ha, hb, fun w hw => ?_⟩
  have hm : w ∈ L := by simp [L, hw]
  simpa only [← hL, Finset.mem_insert, Finset.mem_singleton] using hm

variable {S : Finset V} {P : SimpleGraph V}

/-- Locate both ends and certify that the component has no third end. -/
lemma LinearForest.ends (hP : LinearForest S P) {v : V} (hv : 0 < P.degree v) :
    ∃ a b, a ≠ b ∧ P.degree a = 1 ∧ P.degree b = 1 ∧
      P.Reachable v a ∧ P.Reachable v b ∧
      ∀ w, P.Reachable v w → P.degree w = 1 → w = a ∨ w = b := by
  let C := P.connectedComponentMk v
  let s := C.supp
  have hvs : v ∈ s := rfl
  have deg (x : s) : (P.induce s).degree x = P.degree x.val :=
    degree_induce_of_neighborSet_subset (fun _ h => C.mem_supp_of_adj_mem_supp x.property h)
  have ht : (P.induce s).IsTree :=
    ⟨C.connected_toSimpleGraph, hP.acyclic.induce s⟩
  have : Nontrivial s :=
    nontrivial_of_degree_ne_zero (G := P.induce s) (v := ⟨v,hvs⟩)
      (by rw [deg]; exact hv.ne')
  obtain ⟨a,b,hab,ha,hb,huniq⟩ := tree_ends ht (fun x => (deg x).le.trans (hP.degree_le x))
  refine ⟨a.val, b.val, fun h => hab (Subtype.ext h), (deg a).symm.trans ha,
    (deg b).symm.trans hb, C.reachable_of_mem_supp hvs a.property,
    C.reachable_of_mem_supp hvs b.property, fun w hw hd => ?_⟩
  have hm : w ∈ s := ConnectedComponent.sound hw.symm
  exact (huniq ⟨w,hm⟩ ((deg ⟨w,hm⟩).trans hd)).imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- Join distinct leaves precisely when the forest connects them. -/
def endPairs (P : SimpleGraph V) : SimpleGraph V where
  Adj v w := P.degree v = 1 ∧ P.degree w = 1 ∧ v ≠ w ∧ P.Reachable v w
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

lemma LinearForest.endPairs_degree (hP : LinearForest S P) (v : V) :
    (endPairs P).degree v = if P.degree v = 1 then 1 else 0 := by
  by_cases hv : P.degree v = 1
  · rw [ite_eq_left hv, degree_eq_one_iff_existsUnique_adj]
    obtain ⟨a,b,hab,ha,hb,hva,hvb,hends⟩ := hP.ends (v := v) (by omega)
    rcases hends v .rfl hv with rfl | rfl
    · refine ⟨b, ⟨ha,hb,hab,hvb⟩, fun w hw => ?_⟩
      exact (hends w hw.2.2.2 hw.2.1).resolve_left hw.2.2.1.symm
    · refine ⟨a, ⟨hb,ha,hab.symm,hva⟩, fun w hw => ?_⟩
      exact (hends w hw.2.2.2 hw.2.1).resolve_right hw.2.2.1.symm
  · rw [ite_eq_right hv, degree_eq_zero]
    exact fun _ h => hv h.1

def interior (S : Finset V) (P : SimpleGraph V) : Finset V :=
  S.filter fun v => P.degree v = 2

lemma LinearForest.mem_interior (hP : LinearForest S P) {v : V} :
    v ∈ interior S P ↔ P.degree v = 2 := by
  rw [interior, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨hP.supported.mem_of_degree_pos (by omega), h⟩⟩

variable [DecidableEq V] {X : Finset V} {G F : SimpleGraph V}

lemma LinearForest.endPairs_matching (hP : LinearForest S P) :
    Matching (S \ interior S P) (endPairs P) := by
  have he (v : V) (hv : P.degree v = 1) : v ∈ S \ interior S P :=
    Finset.mem_sdiff.mpr ⟨hP.supported.mem_of_degree_pos (by omega),
      fun h => by have := hP.mem_interior.mp h; omega⟩
  refine ⟨fun {v w} h => ⟨he v h.1, he w h.2.1⟩, fun v => ?_⟩
  rw [hP.endPairs_degree]
  split <;> omega

omit [DecidableEq V] in
lemma LinearForest.degree_kept (hP : LinearForest S P) {v : V}
    (hv : v ∉ interior S P) : (endPairs P).degree v = P.degree v := by
  have := hP.degree_le v
  have := mt hP.mem_interior.mpr hv
  rw [hP.endPairs_degree]
  split <;> omega

lemma LinearForest.demand_contract (hP : LinearForest S P) (X : Finset V)
    (b : V → Bool) (side : Bool) :
    Demand (X ∪ interior S P) (endPairs P) b side = Demand X P b side := by
  unfold Demand
  have hsub : (X ∪ interior S P)ᶜ ⊆ Xᶜ := by
    intro v hv
    exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hv (Finset.mem_union_left _ h)
  calc
    _ = ∑ v ∈ (X ∪ interior S P)ᶜ, if b v = side then 2 - P.degree v else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hP.degree_kept (v := v) (fun hi => Finset.mem_compl.mp hv (Finset.mem_union_right _ hi))]
    _ = _ := by
      refine Finset.sum_subset hsub fun v hv hn => ?_
      have hmem : v ∈ X ∪ interior S P := by simpa only [Finset.mem_compl, not_not] using hn
      have hi := (Finset.mem_union.mp hmem).resolve_left (Finset.mem_compl.mp hv)
      simp [hP.mem_interior.mp hi]

lemma LinearForest.balanced_contract (hP : LinearForest S P) (h : Balanced G X P) :
    Balanced G (X ∪ interior S P) (endPairs P) := by
  intro b hb
  rw [hP.demand_contract, hP.demand_contract]
  exact h b hb

lemma contract_disjoint (h : Disjoint X S) (P : SimpleGraph V) :
    Disjoint (X ∪ interior S P) (S \ interior S P) := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hw
  exact (Finset.mem_union.mp hv).elim (fun hx => Finset.disjoint_left.mp h hx hs) hn

lemma contract_card (h : Disjoint X S) (P : SimpleGraph V) :
    (X ∪ interior S P).card + (S \ interior S P).card = X.card + S.card := by
  have hi : interior S P ⊆ S := Finset.filter_subset _ _
  rw [Finset.card_union_of_disjoint (h.mono_right hi)]
  have := Finset.card_sdiff_add_card_eq_card hi
  omega

omit [Fintype V] [DecidableEq V] in
/-- Any walk whose individual edges can be replaced by walks still connects
the same endpoints. -/
lemma reachable_of_edges {H K : SimpleGraph V}
    (hedge : ∀ ⦃u v⦄, H.Adj u v → K.Reachable u v)
    {v w : V} (h : H.Reachable v w) : K.Reachable v w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (hedge h).trans ih

lemma LinearForest.reach_kept (hP : LinearForest S P) (h : Disjoint X S)
    {v : V} (hv : v ∉ X) :
    ∃ w, w ∉ X ∪ interior S P ∧ P.Reachable v w := by
  by_cases hi : v ∈ interior S P
  · have hd := hP.mem_interior.mp hi
    obtain ⟨a,_,_,ha,_,hva,_⟩ := hP.ends (v := v) (by omega)
    refine ⟨a, fun hm => ?_, hva⟩
    rcases Finset.mem_union.mp hm with hx | hi'
    · exact Finset.disjoint_left.mp h hx (hP.supported.mem_of_degree_pos (by omega))
    · have := hP.mem_interior.mp hi'
      omega
  · exact ⟨v, fun hm => (Finset.mem_union.mp hm).elim hv hi, .rfl⟩

/-- Restore the original paths. No edge of F touches a restored vertex. -/
lemma LinearForest.restore (hP : LinearForest S P) (h : Disjoint X S)
    (hc : Completion G (X ∪ interior S P) (S \ interior S P) (endPairs P) F) :
    Completion G X S P F where
  allowed := hc.allowed
  avoid := fun {_ _} e => ⟨fun hm => (hc.avoid e).1 (Finset.mem_union_left _ hm),
    fun hm => (hc.avoid e).2 (Finset.mem_union_left _ hm)⟩
  external := by
    intro v w e hw
    exact hc.external e ⟨Finset.mem_sdiff.mpr ⟨hw.1,
      fun hi => (hc.avoid e).1 (Finset.mem_union_right _ hi)⟩,
      Finset.mem_sdiff.mpr ⟨hw.2, fun hi => (hc.avoid e).2 (Finset.mem_union_right _ hi)⟩⟩
  degree := by
    intro v hv
    by_cases hi : v ∈ interior S P
    · have h0 : F.degree v = 0 :=
        (F.degree_eq_zero v).mpr fun _ e => (hc.avoid e).1 (Finset.mem_union_right _ hi)
      rw [h0, hP.mem_interior.mp hi, zero_add]
    · rw [← hP.degree_kept hi]
      exact hc.degree v fun hm => (Finset.mem_union.mp hm).elim hv hi
  connect := by
    intro v hv w hw
    obtain ⟨a, ha, hva⟩ := hP.reach_kept h hv
    obtain ⟨b, hb, hwb⟩ := hP.reach_kept h hw
    refine (hva.mono le_sup_right).trans (Reachable.trans ?_ (hwb.symm.mono le_sup_right))
    refine reachable_of_edges ?_ (hc.connect a ha b hb)
    intro x y e
    rcases e with e | e
    · exact e.reachable.mono le_sup_left
    · exact e.2.2.2.mono le_sup_right

end VTHam.Target
