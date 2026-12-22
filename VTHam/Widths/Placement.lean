import VTHam.Widths.Steps

/-!
Pull a request back from the table to actual vertices. Every unfrozen
retained lift has a single side and a single slot. Values on excluded
or frozen points are ignored.
-/

namespace VTHam.Widths
noncomputable section
open scoped Classical

structure Placement (ℓ : ℕ) (V : Type*) where
  side : V → Bool
  slot : V → Slot ℓ
  live : V → Prop

namespace Placement

variable {ℓ : ℕ} {V : Type*} (p : Placement ℓ V)

/-- A layer containing the same slots on both sides. -/
def zone (S : Finset (Slot ℓ)) : Set V := {v | p.live v ∧ p.slot v ∈ S}

/-- The side test here also supports mixed layers. -/
def layer (r : Request ℓ) : Set V :=
  {v | p.live v ∧ p.slot v ∈ r.slots (p.side v)}

@[simp] lemma mem_zone {v : V} {S : Finset (Slot ℓ)} :
    v ∈ p.zone S ↔ p.live v ∧ p.slot v ∈ S := Iff.rfl

@[simp] lemma mem_layer {v : V} {r : Request ℓ} :
    v ∈ p.layer r ↔ p.live v ∧ p.slot v ∈ r.slots (p.side v) := Iff.rfl

lemma zone_diag {S : Finset (Slot ℓ)} (hs : 0 < S.card) :
    p.layer (Request.diag hs) = p.zone S := by
  ext v
  simp only [mem_layer, mem_zone]
  cases p.side v <;> rfl

lemma layer_opposite {U W : Finset (Slot ℓ)} (hu : 0 < U.card) (eq : U.card = W.card)
    (o : Bool) :
    p.layer (Request.opposite hu eq o) =
      (p.zone U ∩ {v | p.side v = o}) ∪ (p.zone W ∩ {v | p.side v ≠ o}) := by
  ext v
  rw [mem_layer, Request.slots_opposite]
  by_cases hv : p.side v = o
  · simp [hv]
  · simp [hv, Ne.symm hv]

lemma separate {S T : Finset (Slot ℓ)} (hs : Disjoint S T) :
    Disjoint (p.zone S) (p.zone T) :=
  Set.disjoint_left.mpr fun _ hs' ht' => Finset.disjoint_left.mp hs hs'.2 ht'.2

lemma apart {r r' : Request ℓ} (hs : r.Apart r') :
    Disjoint (p.layer r) (p.layer r') :=
  Set.disjoint_left.mpr fun v hv hw =>
    Finset.disjoint_left.mp (hs (p.side v)) hv.2 hw.2

lemma zone_union (S T : Finset (Slot ℓ)) :
    p.zone (S ∪ T) = p.zone S ∪ p.zone T := by
  ext v
  simp only [mem_zone, Finset.mem_union, Set.mem_union, and_or_left]

lemma zone_iUnion {I : Type} [Fintype I] (f : I → Finset (Slot ℓ)) :
    p.zone (Finset.univ.biUnion f) = ⋃ i, p.zone (f i) := by
  ext v
  simp only [mem_zone, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_iUnion,
    ← exists_and_left]

lemma partition (v : V) (hv : p.live v) :
    ∃! a : Block ℓ, v ∈ p.zone a.cells := by
  obtain ⟨a,ha,huniq⟩ := Block.unique (p.slot v)
  exact ⟨a, ⟨hv,ha⟩, fun b hb => huniq b hb.2⟩

lemma counted_twice (hℓ : 0 < ℓ) (s : Bool) (I : Finset (Step ℓ)) (v : V) :
    (I.filter (fun k => v ∈ p.layer (step hℓ s k))).card ≤ 2 := by
  apply le_trans _ (at_most_two hℓ s (p.side v) (p.slot v) I)
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hi,hv.2⟩

end Placement

end

end VTHam.Widths
