import VTHam.Target.Reduction
import VTHam.Target.Necessity

/-! # Ordinary Hamilton cycles and paths between specified ends -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G P : SimpleGraph V} {S : Finset V} {x y : V}

omit [Fintype V] in
/-- With no deleted vertices, forget the subtype while retaining every
prescribed edge in the cycle. -/
lemma PrescribedCycle.without_deletions (h : PrescribedCycle G ∅ S P) (hs : Supports S P) :
    ∃ (v : V) (p : (G ⊔ P).Walk v v), p.IsHamiltonianCycle ∧
      ∀ a b, P.Adj a b → s(a,b) ∈ p.edges := by
  obtain ⟨v,p,hp,he⟩ := h
  let f : augmented G ∅ P →g G ⊔ P := ⟨Subtype.val, fun {_ _} e => e⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => Subtype.ext h, fun w => ⟨⟨w,Finset.notMem_empty _⟩, rfl⟩⟩
  refine ⟨f v,p.map f,hp.map hf,fun a b e => ?_⟩
  let a' : {w : V // w ∉ (∅ : Finset V)} := ⟨a,Finset.notMem_empty _⟩
  let b' : {w : V // w ∉ (∅ : Finset V)} := ⟨b,Finset.notMem_empty _⟩
  have hadj : p.toSubgraph.Adj a' b' := (he a' b' (hs e).1 (hs e).2).mpr e
  rw [Walk.edges_map]
  exact List.mem_map.mpr ⟨s(a',b'),Walk.adj_toSubgraph_iff_mem_edges.mp hadj,rfl⟩

omit [DecidableEq V] in
lemma empty_forest : LinearForest (∅ : Finset V) ⊥ where
  supported := fun {_ _} h => False.elim h
  acyclic := isAcyclic_bot
  degree_le := by
    intro v
    have h0 : (⊥ : SimpleGraph V).degree v = 0 :=
      (degree_eq_zero _ _).mpr (fun _ h => h)
    simp only [← ncard_neighborSet] at h0 ⊢
    omega

lemma one_edge_forest (hxy : x ≠ y) : LinearForest {x,y} (edge x y) where
  supported := edge_supported _ _
  acyclic := by
    have h : ¬ (⊥ : SimpleGraph V).Reachable x y := fun e => hxy (reachable_bot.mp e)
    simpa only [bot_sup_eq] using isAcyclic_bot.sup_edge_of_not_reachable h
  degree_le := by
    intro v
    have hd := edge_degree hxy v
    simp only [← ncard_neighborSet] at hd ⊢
    rw [hd]
    split <;> omega

lemma PrescribedCycle.ordinary (h : PrescribedCycle G ∅ ∅ ⊥) :
    ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle := by
  have h' := h.without_deletions empty_forest.supported
  rw [sup_bot_eq] at h'
  obtain ⟨v,p,hp,_⟩ := h'
  exact ⟨v,p,hp⟩

/-- Open the specified edge after rotating and, if needed, reversing the cycle.
This uses the same observation as Chvatal.V49.Through.open_added_edge. -/
lemma open_added_edge {v : V} {p : (G ⊔ edge x y).Walk v v} (hp : p.IsHamiltonianCycle)
    (he : s(x,y) ∈ p.edges) : ∃ q : G.Walk x y, q.IsHamiltonian := by
  let r := p.rotate y (hp.mem_support y)
  have hr : r.IsHamiltonianCycle := (Walk.isHamiltonianCycle_rotate _).mpr hp
  have hrxy : r.toSubgraph.Adj y x := by
    rw [Walk.adj_toSubgraph_iff_mem_edges, Sym2.eq_swap]
    exact (p.rotate_edges y (hp.mem_support y)).perm.mem_iff.mpr he
  obtain ⟨q,hq,hx,hverts⟩ := hr.isCycle.exists_isCycle_snd_verts_eq hrxy
  have hall : q.IsHamiltonianCycle := by
    apply hamiltonian_of_spanning_cycle hq
    intro a
    rw [← q.mem_verts_toSubgraph, hverts, r.mem_verts_toSubgraph]
    exact hr.mem_support a
  have hn : s(x,y) ∉ q.tail.edges := by
    have hc : (Walk.cons (q.adj_snd hq.not_nil) q.tail).IsCycle := by
      rw [q.cons_tail_eq hq.not_nil]
      exact hq
    have hno := ((Walk.cons_isCycle_iff _ _).mp hc).2
    have hpair : s(y,q.snd) = s(x,y) := by rw [hx, Sym2.eq_swap]
    rw [hpair] at hno
    exact hno
  have sub : ∀ e, e ∈ q.tail.edges → e ∈ G.edgeSet := by
    intro e h
    have hh := q.tail.edges_subset_edgeSet h
    rw [edgeSet_sup] at hh
    exact hh.resolve_right fun ht => hn ((show e = s(x,y) from edgeSet_edge_subset ht) ▸ h)
  have htail : ∃ q' : G.Walk q.snd y, q'.IsHamiltonian :=
    ⟨q.tail.transfer G sub, (Walk.isHamiltonian_transfer sub).mpr hall.isHamiltonian_tail⟩
  exact hx ▸ htail

lemma PrescribedCycle.path (h : PrescribedCycle G ∅ {x,y} (edge x y)) (hxy : x ≠ y) :
    ∃ q : G.Walk x y, q.IsHamiltonian := by
  obtain ⟨_,_,hp,he⟩ := h.without_deletions (edge_supported _ _)
  exact open_added_edge hp (he x y ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hxy⟩))

omit [DecidableEq V] in
/-- Transitivity implies regularity with exactly the degree of any vertex. -/
lemma regular_of_transitive (h : ∀ u v : V, ∃ f : G ≃g G, f u = v) (u : V) :
    ∀ v, G.degree v = G.degree u := by
  intro v
  obtain ⟨f,rfl⟩ := h u v
  exact f.degree_eq u

/-- The headline statement uses only a minimum degree bound and places no
extra assumptions on a connected vertex-transitive graph. -/
theorem cycles_of_theoremB (h : TheoremB) :
    ∃ d₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      H.Connected → (∀ u v : W, ∃ f : H ≃g H, f u = v) →
      (∀ v, d₀ ≤ H.degree v) →
      ∃ (v : W) (p : H.Walk v v), p.IsHamiltonianCycle := by
  obtain ⟨c,d₀,_,solve⟩ := h
  refine ⟨max d₀ 1, ?_⟩
  intro W _ _ H hc ht hd
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨hl,hpos⟩ := max_le_iff.mp (hd v)
  have hreg := regular_of_transitive ht v
  have hb : Balanced H ∅ ⊥ :=
    balanced_empty_of_cross hreg hpos empty_forest.degree_le (fun _ _ {_ _} e => False.elim e)
  exact (solve W H _ hc ht hreg hl ∅ ∅ ⊥ (by simp) (by simp) empty_forest hb).ordinary

theorem isHamiltonian_of_theoremB (h : TheoremB) :
    ∃ d₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      H.Connected → (∀ u v : W, ∃ f : H ≃g H, f u = v) →
      (∀ v, d₀ ≤ H.degree v) → H.IsHamiltonian := by
  obtain ⟨d₀,solve⟩ := cycles_of_theoremB h
  exact ⟨d₀,fun W _ _ H hc ht hd _ => solve W H hc ht hd⟩

/-- Specified distinct ends are arbitrary in the non-bipartite case. In the
bipartite case they must lie on opposite sides. -/
theorem paths_of_theoremB (h : TheoremB) :
    ∃ d₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      H.Connected → (∀ u v : W, ∃ f : H ≃g H, f u = v) →
      (∀ v, d₀ ≤ H.degree v) → ∀ x y : W, x ≠ y →
      (∀ b, ProperSides H b → b x ≠ b y) →
      ∃ q : H.Walk x y, q.IsHamiltonian := by
  obtain ⟨c,d₀,hc,solve⟩ := h
  refine ⟨max d₀ (c*2), ?_⟩
  intro W _ _ H hconn ht hd x y hxy hside
  obtain ⟨hl,hsize⟩ := max_le_iff.mp (hd x)
  have hreg := regular_of_transitive ht x
  have hcross (b : W → Bool) (hb : ProperSides H b) : ProperSides (edge x y) b := by
    intro u v he
    rcases ((edge_adj ..).mp he).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hside b hb
    · exact (hside b hb).symm
  have hforest := one_edge_forest hxy
  have hb := balanced_empty_of_cross hreg (by omega) hforest.degree_le hcross
  exact (solve W H _ hconn ht hreg hl ∅ {x,y} (edge x y) (by simp)
    (by simpa [hxy] using hsize) hforest hb).path hxy

/-- The balance condition characterizes solvability in the uniform range. -/
theorem criterion_of_theoremB (h : TheoremB) :
    ∃ c d₀ : ℕ, 0 < c ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) (d : ℕ),
      H.Connected → (∀ u v : W, ∃ f : H ≃g H, f u = v) →
      (∀ v, H.degree v = d) → d₀ ≤ d →
      ∀ (X S : Finset W) (P : SimpleGraph W),
      Disjoint X S → c * (X.card + S.card) ≤ d → LinearForest S P →
      (PrescribedCycle H X S P ↔ Balanced H X P) := by
  obtain ⟨c,d₀,hc,solve⟩ := h
  refine ⟨c,d₀,hc,?_⟩
  intro W _ _ H d hconn ht hr hd X S P hdis hsize hp
  exact ⟨fun hs => hs.balanced hp.supported hdis,
    solve W H d hconn ht hr hd X S P hdis hsize hp⟩

end VTHam.Target
