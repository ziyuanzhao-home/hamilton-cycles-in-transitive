import VTHam.Exits.PathLayers
import V49Ten

/-!
The fifteen CFS copies are connected in their own host, before the
resulting paths are viewed in the ambient graph. This is useful when
the later accounting has to charge only the prescribed supports.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal Chvatal.Access
open scoped Classical

variable {V I : Type*} {G H : SimpleGraph V} {X Z U E : Set V} {t : ℕ}

/-- Enlarge only the ambient graph of a path. -/
def raisePath (h : H ≤ G) (p : SwitchPath H) : SwitchPath G :=
  ⟨p.src, p.dst, p.inGraph (p.walk.toSubgraph.spanningCoe_le.trans h),
    p.inGraph_path _, p.ne⟩

lemma raise_vertices (h : H ≤ G) (p : SwitchPath H) :
    (raisePath h p).vertices = p.vertices := by
  ext x
  have sub : p.graph ≤ G := p.walk.toSubgraph.spanningCoe_le.trans h
  exact Iff.of_eq (congrArg (fun l : List V ↦ x ∈ l) (p.inGraph_support sub))

lemma raise_graph (h : H ≤ G) (p : SwitchPath H) :
    (raisePath h p).graph = p.graph := by
  ext x y
  exact p.inGraph_adj (p.walk.toSubgraph.spanningCoe_le.trans h)

lemma raise_ends (h : H ≤ G) (Q : Set (SwitchPath H)) :
    pairedEnds (raisePath h '' Q) = pairedEnds Q := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, hp, hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨_, ⟨p, hp, rfl⟩, hx⟩

lemma raise_bundle (h : H ≤ G) {Q : Set (SwitchPath H)} (b : Bundle X E Q) :
    Bundle X E (raisePath h '' Q) where
  finite := b.finite.image _
  disjoint := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hn
    rw [raise_vertices, raise_vertices]
    exact b.disjoint hp hq (fun he ↦ hn (congrArg (raisePath h) he))
  ends := by rw [raise_ends]; exact b.ends
  internal := by
    rintro _ ⟨p, hp, rfl⟩ z hz hn
    rw [raise_vertices] at hz
    exact b.internal p hp z hz hn
  long := by
    rintro _ ⟨p, hp, rfl⟩
    have sub : p.graph ≤ G := p.walk.toSubgraph.spanningCoe_le.trans h
    change 2 ≤ (p.inGraph sub).length
    rw [SwitchPath.inGraph, Walk.length_transfer]
    exact b.long p hp

section

variable [Finite V] [Finite I] [Nonempty I]

/-- The labelling of the exits lives in G, but the connecting paths
are found in H, which can be just the union of the allowed supports. -/
theorem restricted_paths (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices)
    (P : Chvatal.V49.Ten.ExitSystem H (ExitLists.allExits W) E)
    (even : Even (Nat.card I)) (h : H ≤ G) :
    ∃ B : ExitPaths W E, ∀ p ∈ B.paths, p.graph ≤ H := by
  let U (i) := (W i).exits
  have groups := groups_exits W disj
  obtain ⟨Q, b, ends, hj⟩ := P.finish U groups rfl (even_exits W disj even) P.full
  obtain ⟨K, hK, ht⟩ := (hj.links_connected groups).exists_isTree_le
  refine ⟨⟨raisePath h '' Q, raise_bundle h b, (raise_ends _ _).trans ends, K, ht, ?_⟩, ?_⟩
  · intro i j e
    obtain ⟨p, hp, x, hx, y, hy, h₁, h₂⟩ := (hK e).2
    exact ⟨_, ⟨p, hp, rfl⟩, x, hx, y, hy, h₁, h₂⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [raise_graph]
    exact p.walk.toSubgraph.spanningCoe_le

end

/-- The non-switch reserve E contains the 15 pairwise disjoint cores.
Z is the whole switch layer, including the unused packet vertices. -/
structure Fifteen (G : SimpleGraph V) (Z E : Set V) (t : ℕ) where
  core : Fin 15 → Set V
  layers : ∀ i, PathLayers G Z (core i) t
  separate : Pairwise fun i j ↦ Disjoint (core i) (core j)
  inside : ∀ i, core i ⊆ E
  avoid : Disjoint Z E

namespace Fifteen

variable (P : Fifteen G Z E t)

/-- Each tree can use only edges of its layer matchings, the attachments
at actual exits, and the ordinary support inside its own core. -/
def allowed (X : Set V) : SimpleGraph V :=
  ⨆ i, ((P.layers i).rails X ⊔ (P.layers i).support.graph)

lemma allowed_le (X : Set V) : P.allowed X ≤ G :=
  iSup_le fun i ↦ sup_le ((P.layers i).rails_le _) (P.layers i).support.sub

theorem system [Finite V] (ht : 0 < t) (sub : X ⊆ Z) :
    Nonempty (Chvatal.V49.Ten.ExitSystem (P.allowed X) X E) := by
  choose T hT using fun i ↦ (P.layers i).exitTree_in ht sub
  have contained (i) : (T i).graph ≤ P.allowed X :=
    (hT i).trans (le_iSup (fun j ↦ ((P.layers j).rails X ⊔ (P.layers j).support.graph)) i)
  exact ⟨P.core, fun i ↦ ⟨(T i).graph, contained i, (T i).connected, (T i).vertices,
    (T i).degree, (T i).leaves, (T i).nonadj⟩,
    P.separate, P.inside, P.avoid.mono_left sub⟩

variable [Finite V] [Finite I] [Nonempty I]

theorem paths (ht : 0 < t) (W : I → CycleSwitch G)
    (disj : Pairwise fun i j ↦ Disjoint (W i).vertices (W j).vertices)
    (sub : ExitLists.allExits W ⊆ Z) (even : Even (Nat.card I)) :
    ∃ B : ExitPaths W E, ∀ p ∈ B.paths, p.graph ≤ P.allowed (ExitLists.allExits W) := by
  obtain ⟨S⟩ := P.system ht sub
  exact restricted_paths W disj S even (P.allowed_le _)

/-- Attach three exits per retained switch. The specific switch and
the access fixed by the input persist unchanged. -/
theorem prepared (ht : 0 < t) {r : I → V} (A : ∀ i, AccessedSwitch G (r i))
    (apart : Pairwise fun i j ↦ Disjoint (A i).vertices (A j).vertices)
    (proper : ∀ i, r i ∉ (A i).switch.vertices)
    (avoid : ∀ i, Disjoint (A i).vertices E)
    (inside : ∀ i, (A i).switch.vertices ⊆ Z) (even : Even (Nat.card I)) :
    ∃ M : Prepared G r E, M.item = A ∧
      ∀ p ∈ M.exits.paths, p.graph ≤ P.allowed (ExitLists.allExits fun i ↦ (A i).switch) := by
  obtain ⟨B, hB⟩ := P.paths ht (fun i ↦ (A i).switch)
    (fun _ _ hn ↦ (apart hn).mono Set.subset_union_left Set.subset_union_left)
    (by rintro x ⟨i, hi⟩; exact inside i ((A i).switch.exits_subset hi)) even
  exact ⟨⟨A, apart, proper, avoid, B⟩, rfl, hB⟩

end Fifteen

end VTHam.Exits
