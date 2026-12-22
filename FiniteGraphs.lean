import VTHam

/-!
# Relabelling finite instances

Optional interface. Run `lake env lean FiniteGraphs.lean` after the build.

The main construction uses small vertex types. Isomorphism with
Fin n transports the entire prescription, including the requirement
that the distinguished vertices induce exactly the prescribed forest.
This removes the universe restriction without changing the constants.
-/

namespace VTHam.FiniteGraphs.Relabel
noncomputable section

open SimpleGraph VTHam.Target
open scoped Classical

universe u v
variable {V : Type u} {W : Type v} (e : W ≃ V)
  {G P : SimpleGraph V} {X S : Finset V}

def pull (U : Finset V) : Finset W := U.map e.symm.toEmbedding

lemma mem {x : W} : x ∈ pull e X ↔ e x ∈ X := by
  rw [pull,Finset.mem_map_equiv]
  rfl

lemma apart (h : Disjoint X S) : Disjoint (pull e X) (pull e S) :=
  Finset.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp h
    ((mem e).mp a) ((mem e).mp b)

lemma transitive (vt : ∀ x y : V, ∃ f : G ≃g G, f x = y) :
    ∀ x y : W, ∃ f : G.comap e ≃g G.comap e, f x = y := by
  intro x y
  let h := SimpleGraph.Iso.comap e G
  obtain ⟨f,hf⟩ := vt (h x) (h y)
  exact ⟨(h.trans f).trans h.symm,show h.symm (f (h x)) = y by rw [hf,h.symm_apply_apply]⟩

lemma sides {b : W → Bool} (h : ProperSides (G.comap e) b) :
    ProperSides G (b ∘ e.symm) := by
  intro x y edge
  apply h
  change G.Adj (e (e.symm x)) (e (e.symm y))
  simpa using edge

lemma prescribe [DecidableEq V] [DecidableEq W]
    (h : PrescribedCycle (G.comap e) (pull e X) (pull e S) (P.comap e)) :
    PrescribedCycle G X S P := by
  let g : {w : W // w ∉ pull e X} ≃ {x : V // x ∉ X} :=
    e.subtypeEquiv fun _ => not_congr (mem e)
  let f : augmented (G.comap e) (pull e X) (P.comap e) →g augmented G X P :=
    ⟨g,fun {_ _} t => t⟩
  obtain ⟨x,p,hp,exactOn⟩ := h
  refine ⟨g x,p.map f,hp.map g.bijective,?_⟩
  intro a b
  obtain ⟨i,rfl⟩ := g.surjective a
  obtain ⟨j,rfl⟩ := g.surjective b
  intro hi hj
  have edge := exactOn i j ((mem e).mpr hi) ((mem e).mpr hj)
  rw [Walk.toSubgraph_map]
  constructor
  · rintro ⟨i',j',adj,ei,ej⟩
    have i' : i' = i := g.injective ei
    have j' : j' = j := g.injective ej
    exact edge.mp (by rwa [i',j'] at adj)
  · exact fun adj => ⟨i,j,edge.mpr adj,rfl,rfl⟩

variable [Fintype V] [Fintype W]

lemma degree (H : SimpleGraph V) (x : W) : (H.comap e).degree x = H.degree (e x) :=
  ((SimpleGraph.Iso.comap e H).degree_eq x).symm

lemma forest (h : LinearForest S P) : LinearForest (pull e S) (P.comap e) where
  supported := fun {_ _} a => ⟨(mem e).mpr (h.supported a).1,(mem e).mpr (h.supported a).2⟩
  acyclic := (SimpleGraph.Iso.comap e P).isAcyclic_iff.mpr h.acyclic
  degree_le := fun x => (degree e _ _).trans_le (h.degree_le (e x))

variable [DecidableEq V] [DecidableEq W]

lemma demand (X : Finset V) (P : SimpleGraph V) (b : W → Bool) (side : Bool) :
    Demand (pull e X) (P.comap e) b side = Demand X P (b ∘ e.symm) side := by
  unfold Demand
  refine Finset.sum_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro x hx
    exact Finset.mem_compl.mpr (mt (mem e).mpr (Finset.mem_compl.mp hx))
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,Finset.mem_compl.mpr (mt (mem e).mp (Finset.mem_compl.mp hy)),rfl⟩
  · intro x _
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    erw [degree e P x]

lemma balance (h : Balanced G X P) :
    Balanced (G.comap e) (pull e X) (P.comap e) := by
  intro b hb
  rw [demand,demand]
  exact h _ (sides e hb)

/-- Same constants and prescription on vertices of any universe. -/
theorem all_forests (main : TheoremB) :
    ∃ c d₀ : ℕ, 0 < c ∧
      ∀ (U : Type u) [Fintype U] [DecidableEq U] (H : SimpleGraph U) (d : ℕ),
      H.Connected → (∀ x y : U, ∃ f : H ≃g H, f x = y) →
      (∀ x, H.degree x = d) → d₀ ≤ d →
      ∀ (X S : Finset U) (P : SimpleGraph U),
      Disjoint X S → c*(X.card + S.card) ≤ d →
      LinearForest S P → Balanced H X P → PrescribedCycle H X S P := by
  obtain ⟨c,d₀,hc,solve⟩ := main
  refine ⟨c,d₀,hc,?_⟩
  intro U _ _ H d conn vt reg hd X S P dis room hp bal
  let f := (Fintype.equivFin U).symm
  exact prescribe f (solve _ (H.comap f) d
    ((SimpleGraph.Iso.comap f H).connected_iff.mpr conn) (transitive _ vt)
    (fun x => (degree f _ x).trans (reg _)) hd _ _ _ (apart f dis)
    (by simpa only [pull,Finset.card_map] using room) (forest f hp) (balance f bal))

theorem all_paths (main : TheoremB) :
    ∃ d₀ : ℕ, ∀ (U : Type u) [Finite U] (H : SimpleGraph U),
      H.Connected → (∀ x y : U, ∃ f : H ≃g H, f x = y) →
      (∀ v, d₀ ≤ (H.neighborSet v).ncard) → ∀ x y : U, x ≠ y →
      (∀ b, ProperSides H b → b x ≠ b y) → ∃ p : H.Walk x y, p.IsHamiltonian := by
  obtain ⟨d₀,solve⟩ := paths_of_theoremB main
  refine ⟨d₀,?_⟩
  intro U _ H conn vt high x y
  let _ := Fintype.ofFinite U
  let f := (Fintype.equivFin U).symm
  obtain ⟨a,rfl⟩ := f.surjective x
  obtain ⟨b,rfl⟩ := f.surjective y
  intro ne opp
  have bound (i) : d₀ ≤ (H.comap f).degree i := by
    rw [degree,← ncard_neighborSet]
    exact high _
  have side (s) (hs : ProperSides (H.comap f) s) : s a ≠ s b := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using opp _ (sides f hs)
  obtain ⟨q,hq⟩ := solve _ _ ((SimpleGraph.Iso.comap f H).connected_iff.mpr conn)
    (transitive f vt) bound a b (fun e => ne (congrArg f e)) side
  let g : H.comap f →g H := ⟨f,fun {_ _} h => h⟩
  exact ⟨q.map g,hq.map g f.bijective⟩

theorem criterion (main : TheoremB) :
    ∃ c d₀ : ℕ, 0 < c ∧
      ∀ (U : Type u) [Fintype U] [DecidableEq U] (H : SimpleGraph U) (d : ℕ),
      H.Connected → (∀ x y : U, ∃ f : H ≃g H, f x = y) →
      (∀ x, H.degree x = d) → d₀ ≤ d →
      ∀ (X S : Finset U) (P : SimpleGraph U),
      Disjoint X S → c*(X.card + S.card) ≤ d → LinearForest S P →
      (PrescribedCycle H X S P ↔ Balanced H X P) := by
  obtain ⟨c,d₀,hc,solve⟩ := all_forests.{u} main
  refine ⟨c,d₀,hc,?_⟩
  intro U _ _ H d conn vt reg hd X S P dis room hp
  exact ⟨fun h => h.balanced hp.supported dis,solve U H d conn vt reg hd X S P dis room hp⟩

theorem all_cycles (main : TheoremB) :
    ∃ d₀ : ℕ, ∀ (U : Type u) [Finite U] (H : SimpleGraph U),
      H.Connected → (∀ x y : U, ∃ f : H ≃g H, f x = y) →
      (∀ v, d₀ ≤ (H.neighborSet v).ncard) → ∃ x, ∃ p : H.Walk x x, p.IsHamiltonianCycle := by
  obtain ⟨d₀,solve⟩ := cycles_of_theoremB main
  refine ⟨d₀,?_⟩
  intro U _ H conn vt high
  let _ := Fintype.ofFinite U
  let f := (Fintype.equivFin U).symm
  have bound (i) : d₀ ≤ (H.comap f).degree i := by
    rw [degree,← ncard_neighborSet]
    exact high _
  obtain ⟨v,q,hq⟩ := solve _ _ ((SimpleGraph.Iso.comap f H).connected_iff.mpr conn)
    (transitive f vt) bound
  let g : H.comap f →g H := ⟨f,fun {_ _} h => h⟩
  exact ⟨f v,q.map g,hq.map f.bijective⟩

end
end VTHam.FiniteGraphs.Relabel

/-!
Universe-polymorphic forms of the construction. Both the cycle and
the path conclusions use the new forest theorem.
-/

noncomputable section
open SimpleGraph
open scoped Classical

namespace VTHam.FiniteGraphs
open Target
universe u

/-- The exact induced prescription, in an arbitrary vertex universe. -/
theorem prescribed_cycles :
    ∃ (γ : ℝ) (d₀ : ℕ), 0 < γ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, G.degree v = d) → d₀ ≤ d →
      ∀ (X S : Finset V) (P : SimpleGraph V),
      Disjoint X S → ((X.card + S.card : ℕ) : ℝ) ≤ γ * d → LinearForest S P →
      (PrescribedCycle G X S P ↔ Balanced G X P) := by
  obtain ⟨c,d₀,hc,solve⟩ := Relabel.criterion.{u} VTHam.theoremB
  have pos : (0:ℝ) < c := by exact_mod_cast hc
  refine ⟨(c:ℝ)⁻¹,d₀,by positivity,?_⟩
  intro V _ _ G d conn vt reg hd X S P dis room hp
  rw [inv_mul_eq_div,le_div_iff₀ pos,mul_comm] at room
  exact solve V G d conn vt reg hd X S P dis (by exact_mod_cast room) hp

/-- Only finiteness is needed as a typeclass assumption on the vertex set. -/
theorem prescribed_ends :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ (G.neighborSet v).ncard) → ∀ x y : V, x ≠ y →
      (∀ b, ProperSides G b → b x ≠ b y) → ∃ p : G.Walk x y, p.IsHamiltonian :=
  Relabel.all_paths VTHam.theoremB

/-- The degree threshold works for any finite vertex type in the given universe. -/
theorem hamilton_cycle :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ f : G ≃g G, f x = y) →
      (∀ v, d₀ ≤ (G.neighborSet v).ncard) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle :=
  Relabel.all_cycles VTHam.theoremB

/-- info: 'VTHam.FiniteGraphs.prescribed_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prescribed_cycles

/-- info: 'VTHam.FiniteGraphs.prescribed_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prescribed_ends

/-- info: 'VTHam.FiniteGraphs.hamilton_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hamilton_cycle


end VTHam.FiniteGraphs
