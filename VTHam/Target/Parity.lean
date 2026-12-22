import VTHam.Target.Forest

/-! # Supplying and then releasing the distinguished true edge -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {X S : Finset V} {G P M F : SimpleGraph V} {a b : V}

omit [Fintype V] [DecidableEq V] in
lemma disjoint_degree_add {A B : SimpleGraph V} (h : Disjoint A B) (v : V)
    [Fintype ((A ⊔ B).neighborSet v)] [Fintype (A.neighborSet v)] [Fintype (B.neighborSet v)] :
    (A ⊔ B).degree v = A.degree v + B.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint v h,
    Finset.card_disjUnion]

omit [Fintype V] in
lemma edge_mem_pair {v w : V} (h : (edge a b).Adj v w) : v ∈ ({a,b} : Finset V) := by
  rcases ((edge_adj ..).mp h).1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

omit [Fintype V] in
lemma edge_supported (a b : V) : Supports {a,b} (edge a b) :=
  fun {_ _} h => ⟨edge_mem_pair h, edge_mem_pair h.symm⟩

lemma edge_degree (h : a ≠ b) (v : V) :
    (edge a b).degree v = if v ∈ ({a,b} : Finset V) then 1 else 0 := by
  split
  next hv =>
    rw [degree_eq_one_iff_existsUnique_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine ⟨b, (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩, fun w hw => ?_⟩
      exact (((edge_adj ..).mp hw).1.resolve_right (fun he => h he.1)).2
    · refine ⟨a, (edge_adj ..).mpr ⟨Or.inr ⟨rfl,rfl⟩,h.symm⟩, fun w hw => ?_⟩
      exact (((edge_adj ..).mp hw).1.resolve_left (fun he => h he.1.symm)).2
  next hv =>
    rw [degree_eq_zero]
    exact fun _ e => hv (edge_mem_pair e)

lemma Matching.add_edge (hM : Matching S M) (h : a ≠ b)
    (hs : Disjoint S {a,b}) : Matching (S ∪ {a,b}) (M ⊔ edge a b) where
  supported := by
    intro v w e
    rcases e with e | e
    · exact ⟨Finset.mem_union_left _ (hM.supported e).1, Finset.mem_union_left _ (hM.supported e).2⟩
    · exact ⟨Finset.mem_union_right _ (edge_mem_pair e), Finset.mem_union_right _ (edge_mem_pair e.symm)⟩
  degree_le := by
    intro v
    have hd : Disjoint M (edge a b) :=
      SimpleGraph.disjoint_left.mpr fun _ _ e f =>
        Finset.disjoint_left.mp hs (hM.supported e).1 (edge_mem_pair f)
    rw [disjoint_degree_add hd, edge_degree h]
    split
    next hv =>
      rw [hM.supported.degree_zero (v := v) (fun hm => Finset.disjoint_left.mp hs hm hv)]
    next => simpa using hM.degree_le v

/-- Release the marked edge by counting it among the real additional edges.
The entire graph traversed by the cycle stays the same. -/
lemma Completion.unmark (hc : Completion G X (S ∪ {a,b}) (M ⊔ edge a b) F)
    (hM : Matching S M) (he : G.Adj a b) (hx : Disjoint X {a,b}) (hs : Disjoint S {a,b}) :
    Completion G X S M (F ⊔ edge a b) where
  allowed := sup_le hc.allowed ((edge_le_iff G).mpr (.inr he))
  avoid := by
    intro v w e
    rcases e with e | e
    · exact hc.avoid e
    · exact ⟨fun h => Finset.disjoint_left.mp hx h (edge_mem_pair e),
        fun h => Finset.disjoint_left.mp hx h (edge_mem_pair e.symm)⟩
  external := by
    intro v w e h
    rcases e with e | e
    · exact hc.external e ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩
    · exact Finset.disjoint_left.mp hs h.1 (edge_mem_pair e)
  degree := by
    intro v hv
    have hf : Disjoint F (edge a b) :=
      SimpleGraph.disjoint_left.mpr fun _ _ e f =>
        hc.external e ⟨Finset.mem_union_right _ (edge_mem_pair f),
          Finset.mem_union_right _ (edge_mem_pair f.symm)⟩
    have hm : Disjoint M (edge a b) :=
      SimpleGraph.disjoint_left.mpr fun _ _ e f =>
        Finset.disjoint_left.mp hs (hM.supported e).1 (edge_mem_pair f)
    have h := hc.degree v hv
    rw [disjoint_degree_add hm] at h
    rw [disjoint_degree_add hf]
    omega
  connect := by
    intro v hv w hw
    rw [sup_assoc, sup_comm (edge a b) M]
    exact hc.connect v hv w hw

lemma neighbor_outside {U : Finset V} (v : V) (h : U.card < G.degree v) :
    ∃ w ∉ U, G.Adj v w := by
  by_contra! hn
  have hsub : G.neighborFinset v ⊆ U := by
    intro w hw
    by_contra hm
    exact hn w hm ((G.mem_neighborFinset v w).mp hw)
  exact Nat.not_le_of_lt h (Finset.card_le_card hsub)

lemma outside_edge {d : ℕ} (hc : G.Connected) (hd : ∀ v, G.degree v = d)
    (h : X.card + S.card < d) :
    ∃ a b, G.Adj a b ∧ Disjoint X {a,b} ∧ Disjoint S {a,b} := by
  have hlt (v : V) : (X ∪ S).card < G.degree v := by
    rw [hd]
    exact lt_of_le_of_lt (Finset.card_union_le _ _) h
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨u, hu, _⟩ := neighbor_outside v (hlt v)
  obtain ⟨w, hw, he⟩ := neighbor_outside u (hlt u)
  have hdis : Disjoint (X ∪ S) {u,w} := by
    refine Finset.disjoint_left.mpr fun x hmem hpair => ?_
    rcases Finset.mem_insert.mp hpair with rfl | hx
    · exact hu hmem
    · exact hw ((Finset.mem_singleton.mp hx) ▸ hmem)
  exact ⟨u,w,he,hdis.mono_left Finset.subset_union_left,hdis.mono_left Finset.subset_union_right⟩

/-- A matching with an unmarked odd exceptional case reduces to one with
a marked edge, using at most two more vertices. -/
lemma complete_matching {d : ℕ} (hc : G.Connected) (hd : ∀ v, G.degree v = d)
    (h : Disjoint X S) (hsize : X.card + S.card < d)
    (hM : Matching S M) (hbal : Balanced G X M)
    (solve : ∀ (S' : Finset V) (M' : SimpleGraph V), Disjoint X S' →
      S'.card ≤ S.card + 2 → Matching S' M' → Balanced G X M' → Marked G X M' →
      ∃ F, Completion G X S' M' F) :
    ∃ F, Completion G X S M F := by
  by_cases hm : Marked G X M
  · exact solve S M h (by omega) hM hbal hm
  have hnon : ¬ ∃ b, ProperSides G b := fun hside => hm (fun hn => (hn hside).elim)
  obtain ⟨a,b,he,hx,hs⟩ := outside_edge hc hd hsize
  have hcard : (S ∪ {a,b}).card ≤ S.card + 2 := by
    rw [Finset.card_union_of_disjoint hs]
    simp [he.ne]
  have hb : Balanced G X (M ⊔ edge a b) := fun s hs' => (hnon ⟨s,hs'⟩).elim
  have hmark : Marked G X (M ⊔ edge a b) := fun _ _ =>
    ⟨a,b,he,Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he.ne⟩)⟩
  obtain ⟨F, hF⟩ := solve _ _ (Finset.disjoint_union_right.mpr ⟨h,hx⟩) hcard
    (hM.add_edge he.ne hs) hb hmark
  exact ⟨_,hF.unmark hM he hx hs⟩

end VTHam.Target
