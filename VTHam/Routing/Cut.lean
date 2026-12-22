import VTHam.Routing.Sides

/-!
The cut and both accesses are chosen in one theorem. The graph K
consists of permitted first edges and H is the switch support.
-/
noncomputable section
open SimpleGraph
open scoped Classical
namespace VTHam.Routing
open Exits

variable {V I E : Type*} {G H H₁ H₂ K : SimpleGraph V}
  {Z₁ Z₂ : Set V} {b : ℕ}

/-- One cut per list. The two ends of a cut have to be sent to the
specified neighbors in the two switch layers. -/
theorem choose_accesses [Finite I] [Finite E] [Finite V]
    (P : PacketPacking H Z₁ b) (Q : PacketPacking H Z₂ b) (hb : 1 ≤ b)
    (hs : H ≤ G) (ks : K ≤ G) (sub₁ : H₁ ≤ H) (sub₂ : H₂ ≤ H)
    (ex₁ : Expands H₁ Z₁ P.uncovered) (ex₂ : Expands H₂ Z₂ Q.uncovered)
    (dis : Disjoint Z₁ Z₂)
    (x y u v : E → V) (ix : Function.Injective x) (iy : Function.Injective y)
    (iu : Function.Injective u) (iv : Function.Injective v)
    (cross : ∀ e f, x e ≠ y f)
    (outx : ∀ e, x e ∉ Z₁ ∪ Z₂) (outy : ∀ e, y e ∉ Z₁ ∪ Z₂)
    (left : ∀ e, u e ∈ Z₁) (right : ∀ e, v e ∈ Z₂)
    (first : ∀ e, K.Adj (x e) (u e)) (second : ∀ e, K.Adj (y e) (v e))
    (L : I → Set E) (sep : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (size : ∀ i, 9 * b ^ 2 ≤ (L i).ncard) :
    ∃ f : I → E, Function.Injective f ∧ (∀ i, f i ∈ L i) ∧
      Nonempty (Approaches G H K (Z₁ ∪ Z₂)
        (Sum.elim (x ∘ f) (y ∘ f)) (Sum.elim (u ∘ f) (v ∘ f))) := by
  obtain ⟨p⟩ := double_hall (fromPackets P hb) (fromPackets Q hb) ex₁ ex₂ iu iv
    left right sep size
  let f := p.cut
  have hx (i) : x (f i) ∉ Z₁ := fun h ↦ outx _ (.inl h)
  have hy (i) : y (f i) ∉ Z₂ := fun h ↦ outy _ (.inr h)
  obtain ⟨l⟩ := fromRoutes (a := x ∘ f) (z := u ∘ f) p.left hb sub₁ hs
    (ix.comp p.distinct) hx p.first_left (fun i ↦ first (f i)) ks
  obtain ⟨r⟩ := fromRoutes (a := y ∘ f) (z := v ∘ f) p.right hb sub₂ hs
    (iy.comp p.distinct) hy p.first_right (fun i ↦ second (f i)) ks
  exact ⟨f,p.distinct,p.member,both_sides l r dis (fun i j ↦ cross (f i) (f j))
    (fun i h ↦ outx _ (.inr h)) (fun i h ↦ outy _ (.inl h))⟩

end VTHam.Routing
