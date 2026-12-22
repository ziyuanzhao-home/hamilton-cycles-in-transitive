import VTHam.Exits.Conflict
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
Contracting blocks of at least 64 vertices. We label each simple
support edge in both directions. Two labels conflict if they use a
common physical vertex. Thus this use of the spanning tree theorem
does not require an orientation or a choice of representatives.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal.Conflict
open scoped Classical

variable {V K : Type*} {G J : SimpleGraph V} {U : Set V} {t : ℕ}

/-- Each crossing edge is counted once, pointing out of the specified side. -/
def cutEdges (J : SimpleGraph V) (U A : Set V) : Set (V × V) :=
  {e | J.Adj e.1 e.2 ∧ e.1 ∈ A ∧ e.2 ∈ U \ A}

/-- Ordinary support on the union of the 64 layers. -/
structure TreeSupport (G : SimpleGraph V) (U : Set V) (t : ℕ) where
  graph : SimpleGraph V
  sub : graph ≤ G
  inside : ∀ ⦃x y⦄, graph.Adj x y → x ∈ U
  degree : ∀ x, (graph.neighborSet x).ncard ≤ 2 * t
  cuts : ∀ A ⊆ U, 64 ≤ A.ncard → 64 ≤ (U \ A).ncard →
    32 * t ≤ (cutEdges graph U A).ncard

abbrev Arc (J : SimpleGraph V) := {e : V × V // J.Adj e.1 e.2}

namespace Arc

def src (e : Arc J) := e.val.1
def dst (e : Arc J) := e.val.2

lemma adj (e : Arc J) : J.Adj (src e) (dst e) := e.property

def touches (e : Arc J) (x : V) : Prop := src e = x ∨ dst e = x

def collisions (J : SimpleGraph V) : Conflicts (Arc J) where
  rel e f := e ≠ f ∧ ∃ x, touches e x ∧ touches f x
  symm := by
    rintro e f ⟨ne, x, he, hf⟩
    exact ⟨ne.symm, x, hf, he⟩
  irrefl e h := h.1 rfl

private lemma incidence [Finite V] (d : ∀ x, (J.neighborSet x).ncard ≤ 2 * t) (x : V) :
    {e : Arc J | touches e x}.ncard ≤ 4 * t := by
  have ds : {e : Arc J | src e = x}.ncard ≤ 2 * t := by
    refine (Set.ncard_le_ncard_of_injOn dst ?_ ?_).trans (d x)
    · intro e he
      exact (show src e = x from he) ▸ adj e
    · intro e he f hf eq
      exact Subtype.ext (Prod.ext ((show src e = x from he).trans
        (show src f = x from hf).symm) eq)
  have dt : {e : Arc J | dst e = x}.ncard ≤ 2 * t := by
    refine (Set.ncard_le_ncard_of_injOn src ?_ ?_).trans (d x)
    · intro e he
      exact (show dst e = x from he) ▸ (adj e).symm
    · intro e he f hf eq
      exact Subtype.ext (Prod.ext eq ((show dst e = x from he).trans
        (show dst f = x from hf).symm))
  change ({e : Arc J | src e = x} ∪ {e : Arc J | dst e = x}).ncard ≤ _
  refine (Set.ncard_union_le _ _).trans ?_
  omega

lemma degree_bound [Finite V] (d : ∀ x, (J.neighborSet x).ncard ≤ 2 * t) :
    ClosedBound (collisions J) (8 * t) := by
  intro e
  let B (x : V) := {f : Arc J | touches f x}
  have sub : {f | f = e ∨ (collisions J).rel f e} ⊆ B (src e) ∪ B (dst e) := by
    rintro f (rfl | ⟨_, x, hf, he⟩)
    · exact .inl (.inl rfl)
    · rcases he with h | h
      · exact .inl (h.symm ▸ hf)
      · exact .inr (h.symm ▸ hf)
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
  exact (Nat.add_le_add (incidence d _) (incidence d _)).trans (by omega)

/-- The projected graph may contain loops and parallel edges. -/
def projection (J : SimpleGraph V) (f : V → K) : Multigraph K (Arc J) where
  src e := f (src e)
  dst e := f (dst e)

def Used (F : Finset (Arc J)) (x y : V) : Prop :=
  ∃ e ∈ F, src e = x ∧ dst e = y

lemma used_adj {F : Finset (Arc J)} {x y : V} (h : Used F x y) : J.Adj x y := by
  obtain ⟨e, _, rfl, rfl⟩ := h
  exact adj e

/-- Restore the actual edges selected between the contracted paths. -/
def matching (F : Finset (Arc J)) : SimpleGraph V where
  Adj x y := Used F x y ∨ Used F y x
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ (used_adj (Or.elim h id id)).ne rfl⟩

lemma matching_le (F : Finset (Arc J)) : matching F ≤ J :=
  fun {_ _} h ↦ Or.elim h used_adj (fun he ↦ (used_adj he).symm)

lemma matching_adj {F : Finset (Arc J)} {e : Arc J} (he : e ∈ F) :
    (matching F).Adj (src e) (dst e) := .inl ⟨e, he, rfl, rfl⟩

private lemma witness {F : Finset (Arc J)} {x y : V} (h : (matching F).Adj x y) :
    ∃ e ∈ F, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x) := by
  rcases h with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact ⟨e, he, .inl h⟩
  · exact ⟨e, he, .inr h⟩

lemma matching_degree [Finite V] {F : Finset (Arc J)} (h : (collisions J).Free F) (x : V) :
    ((matching F).neighborSet x).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro y hy z hz
  obtain ⟨e, he, ey⟩ := witness hy
  obtain ⟨f, hf, fz⟩ := witness hz
  have eq : e = f := by
    by_contra hn
    exact h e he f hf ⟨hn, x, ey.imp And.left And.right, fz.imp And.left And.right⟩
  subst f
  rcases ey with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases fz with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
  · exact hd.symm.trans hd'
  · exact ((adj e).ne (hs.trans hd'.symm)).elim
  · exact ((adj e).ne (hs'.trans hd.symm)).elim
  · exact hs.symm.trans hs'

end Arc


namespace TreeSupport

variable [Finite V] (S : TreeSupport G U t)

/-- The outgoing ordered labels at each part are disjoint from those
at every other part. The bound is therefore at least 32 t per part. -/
theorem dense (ht : 0 < t) (owner : V → K)
    (big : ∀ k, 64 ≤ {x | x ∈ U ∧ owner x = k}.ncard) :
    DensePartitions (Arc.projection S.graph owner) (8 * t) := by
  intro p hp f hf
  let B (i : Fin p) := {x | x ∈ U ∧ f (owner x) = i}
  let C := Across (Arc.projection S.graph owner) f
  let srcClass (e : Arc S.graph) := f (owner (Arc.src e))
  have many (i : Fin p) : 64 ≤ (B i).ncard := by
    obtain ⟨k, rfl⟩ := hf i
    exact (big k).trans (Set.ncard_le_ncard fun _ hx ↦ ⟨hx.1, congrArg f hx.2⟩)
  have out (i : Fin p) (_ : i ∈ Finset.univ) :
      32 * t ≤ {e | e ∈ C ∧ srcClass e = i}.ncard := by
    have : Nontrivial (Fin p) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have sub : B j ⊆ U \ B i :=
      fun _ hx ↦ ⟨hx.1, fun h ↦ hj (hx.2.symm.trans h.2)⟩
    have cut := S.cuts (B i) (fun _ hx ↦ hx.1) (many i)
      ((many j).trans (Set.ncard_le_ncard sub))
    refine cut.trans ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le
      (f := @Subtype.val (V × V) (fun e ↦ S.graph.Adj e.1 e.2))))
    rintro e ⟨he, hx, hy⟩
    exact ⟨⟨e, he⟩, ⟨fun h ↦ hy.2 ⟨hy.1, h.symm.trans hx.2⟩, hx.2⟩, rfl⟩
  have count := count_fibers C srcClass Finset.univ _ out
  rw [Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at count
  exact (Nat.mul_lt_mul_of_pos_left (show p - 1 < p by omega)
    (show 0 < 2 * (8 * t) by omega)).trans_le
      ((Nat.mul_le_mul_right p (show 2 * (8 * t) ≤ 32 * t by omega)).trans count)

/-- A matching of real support edges whose contraction connects all blocks. -/
theorem select [Finite K] (ht : 0 < t) (owner : V → K)
    (big : ∀ k, 64 ≤ {x | x ∈ U ∧ owner x = k}.ncard) :
    ∃ F : Finset (Arc S.graph),
      (Arc.collisions S.graph).Free F ∧
      ∀ i j, (Arc.projection S.graph owner).Linked F i j := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (Arc S.graph)
  obtain ⟨F, _, hf, hcon⟩ := conflict_tree _ _ (Arc.degree_bound S.degree) (S.dense ht owner big)
  exact ⟨F, hf, hcon⟩

end TreeSupport
end VTHam.Exits
