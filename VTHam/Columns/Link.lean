import VTHam.Columns.Halves
import VTHam.Columns.Tracks
import VTHam.Columns.Spread

/-!
The two half-column matchings in a straight step give a unique
successor and predecessor between the corresponding columns.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns.Tracks
open Widths Records

variable {ℓ : ℕ} {V P W : Type} {D : OrderData P} {v : P → V}
    {N : Network V W} {live : W → Bool} {G : SimpleGraph V}
    {p : Placement ℓ V} {s : Bool} {hℓ : 0 < ℓ} {E : V → V → Prop}

lemma nextStep (h : ∀ j : Step ℓ, Nonempty (Pairing (p.layer (step hℓ s j)) p.side E))
    (a : Run ℓ) (i : ℕ) (hi : i < ℓ-1) :
    ∃ e : ↥(sector p s a i) ≃ ↥(sector p s a (i+1)),
      ∀ x, E x.val (e x).val := by
  rw [left p s a i hi, right p s a i hi]
  let j := index a i hi
  let f := fun t ↦ (h (j,t)).some
  exact ⟨Halves.equiv p hℓ s j f, Halves.follows p hℓ s j f⟩

structure PortsOn (D : OrderData P) (v : P → V) (p : Placement ℓ V) (s : Bool) : Prop where
  inj : Function.Injective v
  rng : Set.range v = boundary p s
  balance : ∀ a i j, v i ∈ sector p s a 0 → v j ∈ sector p s a (ℓ-1) →
    D.rank i + D.rank j + 1 = D.cap

def Allowed (G : SimpleGraph V) (N : Network V W) (live : W → Bool) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ w, N.Uses w x y ∧ live w = true

theorem link [Finite W] (hd : 2 ≤ ℓ-1) (ports : PortsOn D v p s)
    (h : ∀ j : Step ℓ, Nonempty (Pairing (p.layer (step hℓ s j)) p.side (Allowed G N live))) :
    ∃ J ≤ G, Nonempty (Straight D v N live (ℓ-1) J (area p s)) := by
  choose e eq using nextStep h
  let S : Sweep (Run ℓ) V (ℓ-1) := ⟨sector p s,separated p s hℓ,e,hd⟩
  exact S.realize ports.inj ports.rng ports.balance (fun a i hi x ↦ (eq a i hi x).1)
    (fun a i hi x ↦ (eq a i hi x).2)

end VTHam.Columns.Tracks
