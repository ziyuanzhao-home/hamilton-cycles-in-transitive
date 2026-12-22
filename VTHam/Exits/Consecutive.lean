import VTHam.Exits.Rows
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
The path layers use ordinary perfect matchings on the two possible
signed pairs of consecutive layers. This file gives the conversion
to equivalences on entire layers, and records which supports are used.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y Z U : Set V} {t : ℕ}

def Paired (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∃ f : ↥X ≃ ↥Y, ∀ x, G.Adj x.val (f x).val

lemma cutEdges_count [Fintype V] (J : SimpleGraph V) (U A : Set V) :
    (cutEdges J U A).ncard =
    ∑ x ∈ A.toFinset, ∑ y ∈ (U \ A).toFinset, if J.Adj x y then 1 else 0 := by
  have eq : (cutEdges J U A).toFinset =
      (A.toFinset ×ˢ (U \ A).toFinset).filter (fun e ↦ J.Adj e.1 e.2) := by
    ext e
    rw [Set.mem_toFinset]
    simp [cutEdges, and_comm, and_left_comm, and_assoc]
  rw [Set.ncard_eq_toFinset_card', eq, Finset.card_filter, Finset.sum_product]

theorem Paired.of_unique (J : SimpleGraph V) (sub : J ≤ G)
    (left : ∀ x ∈ X, ∃! y, y ∈ Y ∧ J.Adj x y)
    (right : ∀ y ∈ Y, ∃! x, x ∈ X ∧ J.Adj x y) : Paired G X Y := by
  have select (x : X) : ∃ y : Y, J.Adj x.val y.val := by
    obtain ⟨y, ⟨hy, adj⟩, _⟩ := left _ x.property
    exact ⟨⟨y, hy⟩, adj⟩
  choose f hf using select
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact (right _ (f y).property).unique ⟨x.property, he ▸ hf x⟩ ⟨y.property, hf y⟩
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x, ⟨hx, hxy⟩, _⟩ := right _ y.property
    exact ⟨⟨x, hx⟩, Subtype.ext ((left x hx).unique
      ⟨(f ⟨x, hx⟩).property, hf ⟨x, hx⟩⟩ ⟨y.property, hxy⟩)⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun x ↦ sub (hf x)⟩

theorem Paired.of_degree [Fintype V] (J : SimpleGraph V) (sub : J ≤ G)
    (deg : ∀ x ∈ X ∪ Y, J.degree x = 1)
    (toY : ∀ x ∈ X, ∀ y, J.Adj x y → y ∈ Y)
    (toX : ∀ y ∈ Y, ∀ x, J.Adj x y → x ∈ X) : Paired G X Y := by
  apply Paired.of_unique J sub
  · intro x hx
    obtain ⟨y, hy, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp (deg x (.inl hx))
    exact ⟨y, ⟨toY _ hx _ hy, hy⟩, fun _ h ↦ unique _ h.2⟩
  · intro y hy
    obtain ⟨x, hx, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp (deg y (.inr hy))
    exact ⟨x, ⟨toX _ hy _ hx.symm, hx.symm⟩, fun _ h ↦ unique _ h.2.symm⟩

def signed (X : Set V) (c : V → Bool) (b : Bool) := {x | x ∈ X ∧ c x = b}

/-- Combine the positive-to-negative and negative-to-positive
preassignments. Their domains need not have the same cardinality. -/
theorem Paired.of_signs (c : V → Bool)
    (pairs : ∀ b, Paired G (signed X c b) (signed Y c (!b))) : Paired G X Y := by
  choose e he using pairs
  let arg (x : X) : ↥(signed X c (c x.val)) := ⟨x.val, x.property, rfl⟩
  let f (x : X) : ↥Y := ⟨(e _ (arg x)).val, (e _ (arg x)).property.1⟩
  have sign (x : X) : c (f x).val = !c x.val := (e _ (arg x)).property.2
  have apply_eq (x : X) (b : Bool) (hb : c x.val = b) :
      (f x).val = (e b ⟨x.val, x.property, hb⟩).val := by
    subst b
    rfl
  have inj : Function.Injective f := by
    intro x y eq
    have h : c x.val = c y.val := by
      have h' := (sign x).symm.trans ((congrArg (fun a : ↥Y ↦ c a.val) eq).trans (sign y))
      simpa using congrArg Bool.not h'
    have h' := (apply_eq x _ h).symm.trans ((congrArg Subtype.val eq).trans (apply_eq y _ rfl))
    have eqv := (e _).injective (Subtype.ext h')
    have underlying := congrArg Subtype.val eqv
    exact Subtype.ext underlying
  have surj : Function.Surjective f := by
    intro y
    let b := !c y.val
    let z : ↥(signed Y c (!b)) := ⟨y.val, y.property, by simp [b]⟩
    obtain ⟨x, eq⟩ := (e b).surjective z
    exact ⟨⟨x.val, x.property.1⟩, Subtype.ext ((apply_eq ⟨x.val, x.property.1⟩ b x.property.2).trans
      (congrArg Subtype.val eq))⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun x ↦ he _ (arg x)⟩

theorem pathLayers_of_pairs (L : Fin 64 → Set V) (cover : U = ⋃ i, L i)
    (separate : Pairwise fun i j ↦ Disjoint (L i) (L j))
    (apart : Disjoint Z U) (p : Paired G Z (L 0))
    (adj : ∀ i : Fin 63, Paired G (L i.castSucc) (L i.succ))
    (support : TreeSupport G U t) : Nonempty (PathLayers G Z U t) := by
  obtain ⟨e, he⟩ := p
  choose f hf using adj
  exact ⟨L, cover, separate, apart, e, he, f, hf, support⟩

namespace PathLayers

/-- Viewing the rails in an arbitrary accounting host only needs
the actual bijections chosen for the preassignments. -/
lemma rails_in (P : PathLayers G Z U t) (X : Set V) (H : SimpleGraph V)
    (start : ∀ z : Z, z.val ∈ X → H.Adj z.val (P.first z).val)
    (step : ∀ i : Fin 63, ∀ x : P.layer i.castSucc, H.Adj x.val (P.step i x).val) :
    P.rails X ≤ H := by
  have fw {x y} (e : P.forward X x y) : H.Adj x y := by
    rcases e with ⟨z, hz, rfl, rfl⟩ | ⟨z, i, rfl, rfl⟩
    · simpa [row, place] using start z hz
    · have h : P.place i.succ = (P.place i.castSucc).trans (P.step i) := by simp [place]
      unfold row
      rw [h]
      exact step i _
  exact fun {_ _} h ↦ Or.elim h fw (fun he ↦ (fw he).symm)

end PathLayers
end VTHam.Exits
