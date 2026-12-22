import VTHam.Exits.Packets
import Mathlib.Data.Set.Pairwise.Basic

/-!
Pack the allowed switch-layer graph. Its uncovered vertices contain
no small induced subgraph of the specified minimum degree. The
expansion assertion of the layer lemma can therefore be applied to
the entire uncovered set.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V} {Z : Set V} {B : ℕ}

structure PacketPacking (G : SimpleGraph V) (Z : Set V) (B : ℕ) where
  blocks : Set (Set V)
  disjoint : blocks.PairwiseDisjoint id
  inside : ∀ S ∈ blocks, S ⊆ Z
  small : ∀ S ∈ blocks, S.ncard ≤ B
  item : blocks → Packet G
  used : ∀ S, (item S).vertices = S.val

namespace PacketPacking

variable (P : PacketPacking G Z B)

def uncovered : Set V := Z \ ⋃₀ P.blocks

lemma outside {z : V} (hu : z ∈ P.uncovered) (S : P.blocks) : z ∉ S.val :=
  fun hz ↦ hu.2 ⟨_, S.property, hz⟩

lemma apart : Pairwise fun i j ↦ Disjoint (P.item i).vertices (P.item j).vertices := by
  intro i j ne
  rw [P.used, P.used]
  exact P.disjoint i.property j.property (fun he ↦ ne (Subtype.ext he))

lemma enter {x : V} (S : P.blocks) (hx : x ∈ S.val) :
    ∃ A : AccessedSwitch G x, A.vertices ⊆ S.val ∧ x ∉ A.switch.vertices := by
  rw [← P.used S] at hx ⊢
  obtain ⟨A, hA, hn, _⟩ := (P.item S).enter hx
  exact ⟨A, hA, hn⟩

end PacketPacking

def NoPatch (G : SimpleGraph V) (R : Set V) (M q : ℕ) : Prop :=
  ∀ Y ⊆ R, Y.Nonempty → Y.ncard ≤ M → ¬ (∀ x ∈ Y, q ≤ (G.neighborSet x ∩ Y).ncard)

/-- This statement uses only the packing graph G; supergraph edges
cannot occur in the chosen packets. -/
theorem pack_switches (d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (Z : Set V) {q M B : ℕ},
      m ≤ q → packetBound d M ≤ B →
      (∀ x ∈ Z, (G.neighborSet x ∩ Z).ncard ≤ d * q) →
      ∃ P : PacketPacking G Z B, NoPatch G P.uncovered M q := by
  obtain ⟨m, hm⟩ := exists_packet.{u} d hd
  refine ⟨m, ?_⟩
  intro V inst G Z q M B hq hb hi
  let ok (S : Set V) := S ⊆ Z ∧ S.ncard ≤ B ∧ ∃ T : Packet G, T.vertices = S
  let F : Set (Set (Set V)) := {D | D.PairwiseDisjoint id ∧ ∀ S ∈ D, ok S}
  have hfam : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨D, ⟨apart, valid⟩, maxD⟩ := F.toFinite.exists_maximal hfam
  choose A hA using fun S : D ↦ (valid S S.property).2.2
  let P : PacketPacking G Z B :=
    ⟨D, apart, fun _ h ↦ (valid _ h).1, fun _ h ↦ (valid _ h).2.1, A, hA⟩
  refine ⟨P, ?_⟩
  intro Y hy hn hsize lo
  let _ := Fintype.ofFinite ↥Y
  have : Nonempty ↥Y := hn.to_subtype
  have low (x : Y) : q ≤ ((G.induce Y).neighborSet x).ncard := by
    rw [induced_count]
    exact lo _ x.property
  have high (x : Y) : ((G.induce Y).neighborSet x).ncard ≤ d * q := by
    rw [induced_count]
    have sub : Y ⊆ Z := fun _ h ↦ (hy h).1
    exact (Set.ncard_le_ncard (Set.inter_subset_inter_right _ sub)).trans (hi _ (sub x.property))
  obtain ⟨T, hT⟩ := hm (G.induce Y) hq low high
  let f : G.induce Y →g G := (Embedding.induce Y).toHom
  have hf : Function.Injective f := Subtype.val_injective
  let Q := T.map f hf
  have used : Q.vertices = f '' T.vertices := T.map_vertices f hf
  have sub : Q.vertices ⊆ Y := by
    rw [used]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have size : Q.vertices.ncard ≤ B := by
    rw [used, Set.ncard_image_of_injective _ hf]
    have h : Nat.card ↥Y ≤ M := by simpa using hsize
    exact hT.trans ((packetBound_mono _ h).trans hb)
  have add : insert Q.vertices D ∈ F := by
    refine ⟨apart.insert ?_, ?_⟩
    · intro S hs _
      exact Set.disjoint_left.mpr (fun _ hx ↦ P.outside (hy (sub hx)) ⟨S, hs⟩)
    · rintro S (rfl | hs)
      · exact ⟨fun _ h ↦ (hy (sub h)).1, size, Q, rfl⟩
      · exact valid S hs
  have mem : Q.vertices ∈ D := maxD add (Set.subset_insert _ _) (Set.mem_insert _ _)
  obtain ⟨x, hx⟩ := Q.nonempty
  exact P.outside (hy (sub hx)) ⟨Q.vertices, mem⟩ hx

end VTHam.Exits
