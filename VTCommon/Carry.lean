import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Card

/-! # Images of vertex sets under graph automorphisms -/

namespace VT73.Ten.Layers

open Finset SimpleGraph

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {x : V}

def carry (e : G ≃g G) (B : Finset V) := B.map e.toEquiv.toEmbedding

lemma in_carry (e : G ≃g G) : x ∈ carry e B ↔ e.symm x ∈ B := by
  rw [carry, Finset.mem_map_equiv]
  rfl

lemma carry_size (e : G ≃g G) (B : Finset V) : (carry e B).card = B.card :=
  by rw [carry, card_map]

end VT73.Ten.Layers
