import VTHam.Exits.Matching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
A real path through each of the 64 layers, followed by a matching of
ordinary support edges joining the paths. Only a requested subset X
of the initial points Z is attached. In particular no unused point of
a switch packet becomes an internal vertex.

The indexing by consecutive layer equivalences follows the path
construction in Chvatal.Modules.Classes. The layers here are sets,
and their union, rather than a subcollection of paths, is prescribed.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {Z U X : Set V} {t : ℕ}

structure PathLayers (G : SimpleGraph V) (Z U : Set V) (t : ℕ) where
  layer : Fin 64 → Set V
  cover : U = ⋃ i, layer i
  separate : Pairwise fun i j ↦ Disjoint (layer i) (layer j)
  apart : Disjoint Z U
  first : ↥Z ≃ ↥(layer 0)
  start : ∀ z, G.Adj z.val (first z).val
  step : ∀ i : Fin 63, ↥(layer i.castSucc) ≃ ↥(layer i.succ)
  link : ∀ (i : Fin 63) (x : layer i.castSucc), G.Adj x.val (step i x).val
  support : TreeSupport G U t

namespace PathLayers

variable (P : PathLayers G Z U t)

def place : ∀ i, ↥Z ≃ ↥(P.layer i) :=
  Fin.induction P.first (fun i e ↦ e.trans (P.step i))

def row (z : Z) (i : Fin 64) : V := (P.place i z).val

lemma starts (z : Z) : G.Adj z.val (P.row z 0) := by
  simpa [row, place] using P.start z

lemma step_adj (z : Z) (i : Fin 63) :
    G.Adj (P.row z i.castSucc) (P.row z i.succ) := by
  have h : P.place i.succ = (P.place i.castSucc).trans (P.step i) := by simp [place]
  unfold row
  rw [h]
  exact P.link i _

lemma mem (z : Z) (i : Fin 64) : P.row z i ∈ U := by
  exact P.cover.ge (Set.mem_iUnion.mpr ⟨i, (P.place i z).property⟩)

lemma not_start (z : Z) (i : Fin 64) : P.row z i ∉ Z :=
  fun h ↦ Set.disjoint_left.mp P.apart h (P.mem z i)

lemma unique {z w : Z} {i j : Fin 64} (h : P.row z i = P.row w j) :
    z = w ∧ i = j := by
  have eq : i = j := by
    by_contra hn
    have hw : P.row w j ∈ P.layer j := (P.place j w).property
    have hz : P.row z i ∈ P.layer i := (P.place i z).property
    exact Set.disjoint_left.mp (P.separate hn) hz (h.symm ▸ hw)
  subst j
  exact ⟨(P.place i).injective (Subtype.ext h), rfl⟩

lemma covers {x : V} (h : x ∈ U) : ∃ z i, P.row z i = x := by
  rw [P.cover] at h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  refine ⟨(P.place i).symm ⟨x, hi⟩, i, ?_⟩
  simp [row]

/-- Recover a path label at every vertex that a support edge can visit. -/
noncomputable def owner (z₀ : Z) (x : V) : ↥Z :=
  if h : x ∈ U then (P.covers h).choose else z₀

lemma owner_row (z₀ z : Z) (i : Fin 64) : P.owner z₀ (P.row z i) = z := by
  rw [owner, dite_eq_left (P.mem z i)]
  obtain ⟨j, h⟩ := (P.covers (P.mem z i)).choose_spec
  exact (P.unique h).1

lemma big [Finite V] (z₀ z : Z) :
    64 ≤ {x | x ∈ U ∧ P.owner z₀ x = z}.ncard := by
  have h : (Set.univ : Set (Fin 64)).ncard = 64 := by simp
  refine h.ge.trans (Set.ncard_le_ncard_of_injOn (P.row z) ?_ ?_)
  · exact fun i _ ↦ ⟨P.mem z i, P.owner_row z₀ z i⟩
  · exact fun _ _ _ _ eq ↦ (P.unique eq).2

/-- Forward edges of the paths, including the attachments only at X. -/
def forward (X : Set V) (x y : V) : Prop :=
  (∃ z : Z, z.val ∈ X ∧ z.val = x ∧ P.row z 0 = y) ∨
  (∃ (z : Z) (i : Fin 63), P.row z i.castSucc = x ∧ P.row z i.succ = y)

lemma forward_adj {x y : V} (h : P.forward X x y) : G.Adj x y := by
  rcases h with ⟨z, _, rfl, rfl⟩ | ⟨z, i, rfl, rfl⟩
  · exact P.starts z
  · exact P.step_adj z i

lemma forward_mem {x y : V} (h : P.forward X x y) : x ∈ U ∪ X ∧ y ∈ U := by
  rcases h with ⟨z, hx, rfl, rfl⟩ | ⟨z, i, rfl, rfl⟩
  · exact ⟨.inr hx, P.mem _ _⟩
  · exact ⟨.inl (P.mem _ _), P.mem _ _⟩

lemma forward_right {x y z : V} (h : P.forward X x y) (h' : P.forward X x z) :
    y = z := by
  rcases h with ⟨a, _, rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ <;>
    rcases h' with ⟨b, _, eq, rfl⟩ | ⟨b, j, eq, rfl⟩
  · rw [show b = a from Subtype.ext eq]
  · exact (P.not_start b _ (eq.symm ▸ a.property)).elim
  · exact (P.not_start a _ (eq ▸ b.property)).elim
  · obtain ⟨rfl, hij⟩ := P.unique eq
    rw [Fin.castSucc_injective _ hij]

lemma forward_left {x y z : V} (h : P.forward X y x) (h' : P.forward X z x) :
    y = z := by
  rcases h with ⟨a, _, rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ <;>
    rcases h' with ⟨b, _, rfl, eq⟩ | ⟨b, j, rfl, eq⟩
  · rw [(P.unique eq).1]
  · exact (Fin.succ_ne_zero _ (P.unique eq).2).elim
  · exact (Fin.succ_ne_zero _ (P.unique eq).2.symm).elim
  · obtain ⟨rfl, hij⟩ := P.unique eq
    rw [Fin.succ_injective _ hij]

def rails (X : Set V) : SimpleGraph V where
  Adj x y := P.forward X x y ∨ P.forward X y x
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ (P.forward_adj (Or.elim h id id)).ne rfl⟩

lemma rails_le (X : Set V) : P.rails X ≤ G :=
  fun {_ _} h ↦ Or.elim h (P.forward_adj) (fun h' ↦ (P.forward_adj h').symm)

lemma rails_degree [Finite V] (X : Set V) (x : V) :
    ((P.rails X).neighborSet x).ncard ≤ 2 := by
  have h₁ : {y | P.forward X x y}.ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr (fun _ a _ b ↦ P.forward_right a b)
  have h₂ : {y | P.forward X y x}.ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr (fun _ a _ b ↦ P.forward_left a b)
  change ({y | P.forward X x y} ∪ {y | P.forward X y x}).ncard ≤ _
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add h₁ h₂)

lemma rails_reach (X : Set V) (z : Z) (i : Fin 64) :
    (P.rails X).Reachable (P.row z 0) (P.row z i) := by
  induction i using Fin.induction with
  | zero => exact Reachable.rfl
  | succ j ih =>
    exact ih.trans (Adj.reachable (show (P.rails X).Adj
      (P.row z j.castSucc) (P.row z j.succ) from .inl (.inr ⟨z, j, rfl, rfl⟩)))


variable {F : Finset (Arc P.support.graph)}

def joined (X : Set V) (F : Finset (Arc P.support.graph)) : SimpleGraph V :=
  P.rails X ⊔ Arc.matching F

lemma joined_sub (X : Set V) (F : Finset (Arc P.support.graph)) : P.joined X F ≤ G :=
  sup_le (P.rails_le X) ((Arc.matching_le F).trans P.support.sub)

lemma joined_degree [Finite V] (X : Set V) (h : (Arc.collisions P.support.graph).Free F)
    (x : V) : ((P.joined X F).neighborSet x).ncard ≤ 3 := by
  rw [joined, neighborSet_sup]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add (P.rails_degree X x) (Arc.matching_degree h x))

lemma joined_mem {x y : V} (h : (P.joined X F).Adj x y) : x ∈ U ∪ X := by
  rcases h with (h | h) | h
  · exact (P.forward_mem h).1
  · exact .inl (P.forward_mem h).2
  · exact .inl (P.support.inside (Arc.matching_le F h))

lemma outside {x y : V} (hx : x ∈ Z) (h : (P.joined X F).Adj x y) : P.forward X x y := by
  rcases h with (h | h) | h
  · exact h
  · exact (Set.disjoint_left.mp P.apart hx (P.forward_mem h).2).elim
  · exact (Set.disjoint_left.mp P.apart hx
      (P.support.inside (Arc.matching_le F h))).elim

lemma follow (z₀ : Z) (X : Set V) {x : V} (hx : x ∈ U) :
    (P.joined X F).Reachable (P.row (P.owner z₀ x) 0) x := by
  obtain ⟨z, i, rfl⟩ := P.covers hx
  rw [P.owner_row]
  exact (P.rails_reach X z i).mono le_sup_left

lemma connected (z₀ : Z) (sub : X ⊆ Z)
    (links : ∀ z w, (Arc.projection P.support.graph (P.owner z₀)).Linked F z w)
    (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) : (P.joined X F).Reachable x y := by
  have step (e : Arc P.support.graph) (he : e ∈ F) :
      (P.joined X F).Reachable (P.row (P.owner z₀ (Arc.src e)) 0)
        (P.row (P.owner z₀ (Arc.dst e)) 0) := by
    have h := P.support.inside (Arc.adj e)
    have h' := P.support.inside (Arc.adj e).symm
    exact (P.follow z₀ X h).trans (((Arc.matching_adj he).reachable.mono le_sup_right).trans
      (P.follow z₀ X h').symm)
  have reach (z w : Z) : (P.joined X F).Reachable (P.row z 0) (P.row w 0) := by
    induction links z w with
    | refl => exact Reachable.rfl
    | edge he => exact step _ he
    | symm _ ih => exact ih.symm
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  have tap (v : V) (hv : v ∈ X) : (P.joined X F).Adj v (P.row ⟨v, sub hv⟩ 0) :=
    .inl (.inl (.inl ⟨⟨v, sub hv⟩, hv, rfl, rfl⟩))
  exact (tap x hx).reachable.trans ((reach _ _).trans (tap y hy).reachable.symm)

end PathLayers
end VTHam.Exits
