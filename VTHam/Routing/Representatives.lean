import VTHam.Routing.Hall
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
The bipartite graph between lists and uncovered vertices on one side,
and blocks and uncovered vertices on the other. The estimate is uniform
over the possible blocks and the lists.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Routing

variable {V I B : Type*}

def boundary (G : SimpleGraph V) (Z S : Set V) : Set V :=
  {y | y ∈ Z ∧ y ∉ S ∧ ∃ x ∈ S, G.Adj x y}

def Expands (G : SimpleGraph V) (Z R : Set V) : Prop :=
  ∀ S ⊆ R, S.ncard ≤ 2 * (boundary G Z S).ncard

/-- The uncovered vertices are precisely the singletons added separately
to the disjoint family of blocks. -/
structure Packing (Z R : Set V) (P : B → Set V) (b : ℕ) : Prop where
  pos : 1 ≤ b
  outside : R ⊆ Z
  inside : ∀ j, P j ⊆ Z
  cover : ∀ y ∈ Z, y ∈ R ∨ ∃ j, y ∈ P j
  away : ∀ j, Disjoint R (P j)
  separated : Pairwise (fun j k ↦ Disjoint (P j) (P k))
  small : ∀ j, (P j).ncard ≤ b

variable {Z R : Set V} {P : B → Set V} {b : ℕ}

def part (P : B → Set V) : B ⊕ R → Set V :=
  Sum.elim P (fun x ↦ {x.val})

def row (G : SimpleGraph V) (L : I → Set V) : I ⊕ R → Set V :=
  Sum.elim L (fun x ↦ {y | x.val = y ∨ G.Adj x.val y})

def targets (G : SimpleGraph V) (L : I → Set V) (P : B → Set V) (x : I ⊕ R) :
    Set (B ⊕ R) := {z | ∃ y ∈ row G L x, y ∈ part P z}

lemma Packing.hit (h : Packing Z R P b) {y : V} (hy : y ∈ Z) :
    ∃ z : B ⊕ R, y ∈ part P z := by
  rcases h.cover y hy with hr | ⟨j, hj⟩
  · exact ⟨.inr ⟨y, hr⟩, rfl⟩
  · exact ⟨.inl j, hj⟩

lemma Packing.size (h : Packing Z R P b) (z : B ⊕ R) :
    (part P z).ncard ≤ b := by
  cases z with
  | inl j => exact h.small j
  | inr x => simpa [part] using h.pos

lemma Packing.assign [Finite V] [Finite I] [Finite B]
    (h : Packing Z R P b) (G : SimpleGraph V) (ex : Expands G Z R)
    (L : I → Set V) (inside : ∀ i, L i ⊆ Z)
    (wide : ∀ s : Set I, 3 * b * s.ncard ≤ (collect L s).ncard) :
    ∃ f : I ⊕ R → B ⊕ R, Function.Injective f ∧ ∀ x, f x ∈ targets G L P x := by
  classical
  apply hall
  intro t
  let K : Set I := Sum.inl ⁻¹' t
  let A : Set R := Sum.inr ⁻¹' t
  let S : Set V := Subtype.val '' A
  let D : Set (B ⊕ R) := Sum.inr '' A
  let N := collect (targets G L P) t
  let U := N \ D
  let Y := collect (part P) U
  have hs : S ⊆ R := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have sc : S.ncard = A.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have dc : D.ncard = A.ncard :=
    Set.ncard_image_of_injective _ Sum.inr_injective
  have dn : D ⊆ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨.inr x, hx, x.val, Or.inl rfl, rfl⟩
  have nc : U.ncard + A.ncard = N.ncard := by
    rw [← dc]
    exact Set.ncard_sdiff_add_ncard_of_subset dn
  have yc : Y.ncard ≤ b * U.ncard := collect_card _ _ (fun z _ ↦ h.size z)
  have extra (x) (hx : x ∈ t) (y : V) (hy : y ∈ Z) (ny : y ∉ S)
      (hr : y ∈ row G L x) : y ∈ Y := by
    obtain ⟨z, hz⟩ := h.hit hy
    have nz : z ∉ D := by
      rintro ⟨a, ha, rfl⟩
      change y = a.val at hz
      exact ny ⟨a, ha, hz.symm⟩
    exact ⟨z, ⟨⟨x, hx, y, hr, hz⟩, nz⟩, hz⟩
  have e₁ : boundary G Z S ⊆ Y := by
    rintro y ⟨hy, ny, _, ⟨a, ha, rfl⟩, hadj⟩
    exact extra (.inr a) ha y hy ny (Or.inr hadj)
  have e₂ : collect L K ⊆ S ∪ Y := by
    rintro y ⟨i, hi, hy⟩
    by_cases hys : y ∈ S
    · exact Or.inl hys
    · exact Or.inr (extra (.inl i) hi y (inside i hy) hys hy)
  have sBound : S.ncard ≤ 2 * Y.ncard :=
    (ex S hs).trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard e₁))
  have kBound : 3 * b * K.ncard ≤ S.ncard + Y.ncard :=
    (wide K).trans ((Set.ncard_le_ncard e₂).trans (Set.ncard_union_le _ _))
  have ku : K.ncard ≤ U.ncard := by
    have hh : 3 * b * K.ncard ≤ 3 * b * U.ncard := by
      rw [Nat.mul_assoc 3 b U.ncard]
      omega
    have hb := h.pos
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  rw [split_card t]
  change K.ncard + A.ncard ≤ N.ncard
  omega

end VTHam.Routing
