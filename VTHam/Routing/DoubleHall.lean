import VTHam.Routing.Paths
import VTHam.Routing.Copies
import Mathlib.Tactic.Ring

/-!
Simultaneous selection of cut edges and accesses. The second application
of Hall is made only to the candidates surviving the first one.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Routing

variable {V I E B B₁ B₂ : Type*} {Z R : Set V} {G : SimpleGraph V}
    {P : B → Set V} {b : ℕ} {L L' : I → Set V}

def Route.changeList {A A' : Set V} (p : Route G R P A) (h : p.first ∈ A') :
    Route G R P A' :=
  ⟨p.first, p.last, p.block, h, p.final_mem, p.path, p.simple, p.before⟩

def Routes.changeLists (p : Routes G R P L) (h : ∀ i, (p.get i).first ∈ L' i) :
    Routes G R P L' where
  get i := (p.get i).changeList (h i)
  distinct := p.distinct
  disjoint := p.disjoint

structure JointChoice (G₁ G₂ : SimpleGraph V) (R₁ R₂ : Set V)
    (P₁ : B₁ → Set V) (P₂ : B₂ → Set V) (z₁ z₂ : E → V) (lists : I → Set E) where
  cut : I → E
  member : ∀ i, cut i ∈ lists i
  distinct : Function.Injective cut
  left : Routes G₁ R₁ P₁ (fun i ↦ z₁ '' lists i)
  right : Routes G₂ R₂ P₂ (fun i ↦ z₂ '' lists i)
  first_left : ∀ i, (left.get i).first = z₁ (cut i)
  first_right : ∀ i, (right.get i).first = z₂ (cut i)

variable {Z₁ Z₂ R₁ R₂ : Set V} {P₁ : B₁ → Set V} {P₂ : B₂ → Set V}
  {G₁ G₂ : SimpleGraph V} {z₁ z₂ : E → V} {lists : I → Set E}

theorem double_hall [Finite I] [Finite V] [Finite B₁] [Finite B₂] [Finite E]
    (pk₁ : Packing Z₁ R₁ P₁ b) (pk₂ : Packing Z₂ R₂ P₂ b)
    (ex₁ : Expands G₁ Z₁ R₁) (ex₂ : Expands G₂ Z₂ R₂)
    (h₁ : Function.Injective z₁) (h₂ : Function.Injective z₂)
    (in₁ : ∀ e, z₁ e ∈ Z₁) (in₂ : ∀ e, z₂ e ∈ Z₂)
    (sep : Pairwise (fun i j ↦ Disjoint (lists i) (lists j)))
    (size : ∀ i, 9 * b ^ 2 ≤ (lists i).ncard) :
    Nonempty (JointChoice G₁ G₂ R₁ R₂ P₁ P₂ z₁ z₂ lists) := by
  classical
  let m := 3 * b
  let A : I × Fin m → Set V := fun q ↦ z₁ '' lists q.1
  have aw : Wide A (3 * b) :=
    ((wide_disjoint sep size).map h₁).copies (by dsimp [m]; exact le_of_eq (by ring))
  have ai (q : I × Fin m) : A q ⊆ Z₁ := by
    rintro _ ⟨e, _, rfl⟩
    exact in₁ e
  obtain ⟨left⟩ := route_lists pk₁ ex₁ ai aw
  have picked (q : I × Fin m) : ∃ e ∈ lists q.1, z₁ e = (left.get q).first :=
    (left.get q).listed
  choose f hf hstart using picked
  have finj : Function.Injective f := by
    intro x y h
    apply left.first_injective
    change (left.get x).first = (left.get y).first
    rw [← hstart, ← hstart, h]
  let C : I → Set V := fun i ↦ Set.range (fun j : Fin m ↦ z₂ (f (i,j)))
  have cw : Wide C (3 * b) := wide_rows (z₂ ∘ f) (h₂.comp finj)
  have ci (i : I) : C i ⊆ Z₂ := by
    rintro _ ⟨j, rfl⟩
    exact in₂ _
  obtain ⟨right⟩ := route_lists pk₂ ex₂ ci cw
  have selected (i : I) : ∃ j : Fin m, z₂ (f (i,j)) = (right.get i).first :=
    (right.get i).listed
  choose j hj using selected
  let g : I → I × Fin m := fun i ↦ (i, j i)
  have ginj : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
  have valid (i : I) : (right.get i).first ∈ z₂ '' lists i :=
    ⟨f (g i), hf (g i), hj i⟩
  exact ⟨⟨f ∘ g, fun i ↦ hf (g i), finj.comp ginj, left.restrict g ginj,
    right.changeLists (L' := fun i ↦ z₂ '' lists i) valid,
    fun i ↦ (hstart (g i)).symm, fun i ↦ (hj i).symm⟩⟩

end VTHam.Routing
