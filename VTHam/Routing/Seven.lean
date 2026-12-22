import VTHam.Routing.DoubleHall
import VTHam.Exits.Conflict

/-!
Seven alternatives suffice to attach an arbitrary small outside layer
to nonconsecutive vertices or matching edges of the cycle packing.
-/
noncomputable section
open Set SimpleGraph Chvatal.Conflict
open scoped Classical

namespace VTHam.Routing

variable {V I E B : Type*}

def clashes (C : SimpleGraph B) (p : E → B) : Conflicts E where
  rel x y := C.Adj (p x) (p y)
  symm := fun h ↦ h.symm
  irrefl := fun _ h ↦ h.ne rfl

theorem chosen_blocks [Finite B] [Finite I] (C : SimpleGraph B)
    (deg : ∀ j, (C.neighborSet j).ncard ≤ 2)
    (p : I × Fin 7 → B) (hp : Function.Injective p) :
    ∃ f : I → I × Fin 7, (∀ i, (f i).1 = i) ∧
      ∀ i j, ¬ C.Adj (p (f i)) (p (f j)) := by
  have bd : VTHam.Exits.ClosedBound (clashes C p) 3 := by
    intro x
    have into : {y | y = x ∨ (clashes C p).rel y x} ⊆
        p ⁻¹' insert (p x) (C.neighborSet (p x)) := by
      rintro y (rfl | h)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (show C.Adj (p x) (p y) from (show C.Adj (p y) (p x) from h).symm)
    have bound : (insert (p x) (C.neighborSet (p x))).ncard ≤ 3 := by
      rw [Set.ncard_insert_of_notMem (show p x ∉ C.neighborSet (p x) from fun h ↦
        (show C.Adj (p x) (p x) from h).ne rfl)]
      exact Nat.succ_le_succ (deg _)
    exact (Set.ncard_le_ncard_of_injOn p (fun _ h ↦ into h) hp.injOn).trans bound
  have long (i : I) : 2 * 3 < {x : I × Fin 7 | x.1 = i}.ncard := by
    let f : Fin 7 → I × Fin 7 := fun j ↦ (i,j)
    have inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
    have sub : Set.range f ⊆ {x : I × Fin 7 | x.1 = i} := by
      rintro _ ⟨j, rfl⟩
      exact rfl
    apply lt_of_lt_of_le _ (Set.ncard_le_ncard sub)
    rw [Set.ncard_range_of_injective inj]
    simp [Nat.card_eq_fintype_card]
  exact VTHam.Exits.conflict_choice Prod.fst _ bd long

variable {Z R : Set V} {G : SimpleGraph V} {P : B → Set V} {L : I → Set V} {b : ℕ}

theorem seven [Finite I] [Finite V] [Finite B]
    (pk : Packing Z R P b) (hb : b ≤ 2) (ex : Expands G Z R)
    (inside : ∀ i, L i ⊆ Z) (size : Wide L 50)
    (C : SimpleGraph B) (deg : ∀ j, (C.neighborSet j).ncard ≤ 2) :
    ∃ p : Routes G R P L, ∀ i j, ¬ C.Adj (p.get i).block (p.get j).block := by
  let A : I × Fin 7 → Set V := fun q ↦ L q.1
  have wide : Wide A (3 * b) := size.copies (by omega)
  have sub : ∀ q, A q ⊆ Z := fun q ↦ inside q.1
  obtain ⟨p⟩ := route_lists pk ex sub wide
  obtain ⟨f, h, hf⟩ := chosen_blocks C deg (fun q ↦ (p.get q).block) p.distinct
  have hin : Function.Injective f := Function.LeftInverse.injective (g := Prod.fst) h
  have hmem (i) : ((p.restrict f hin).get i).first ∈ L i := by
    have u : (p.get (f i)).first ∈ L (f i).1 := (p.get (f i)).listed
    rw [h] at u
    exact u
  exact ⟨(p.restrict f hin).changeLists (L' := L) hmem, hf⟩

end VTHam.Routing
