import VTHam.Routing.Cut
import VTHam.Exits.Connect

/-!
The fifteen trees are used only after the root assignment is fixed.
The first edge at each root is prescribed and is charged separately
from all the edges inside the reserve.
-/
noncomputable section
open SimpleGraph Chvatal Chvatal.Access
open scoped Classical
namespace VTHam.Routing
open Exits

variable {V I : Type*} {G H K : SimpleGraph V} {Z E : Set V} {t : ℕ}
  {a z : I → V} {P : Fifteen G Z E t}

namespace Approaches
variable (q : Approaches G H K Z a z)

lemma route_le : routeGraph q.e ≤ K ⊔ H := iSup_le q.support

lemma wire [Finite I] [Finite V] [Nonempty I] (P : Fifteen G Z E t)
    (ht : 0 < t) (inc : H ≤ G) (off : Disjoint Z E)
    (out : ∀ i, a i ∉ E) (even : Even (Nat.card I)) :
    ∃ M : Prepared G a E, Wired q.e P M := by
  refine P.wire q.e ht inc q.apart ?_ q.packets even
  intro i
  apply Disjoint.mono_left (q.inside i)
  refine Set.disjoint_left.mpr ?_
  rintro x (hx|hx) he
  · exact out i (hx ▸ he)
  · exact Set.disjoint_left.mp off hx he

variable {M : Prepared G a E} (done : Wired q.e P M)

include done in
lemma blue_first [Finite V] (i : I) : Blue.first M i = z i :=
  (done.first_prescribed (fun _ ↦ false) i (q.nonempty i)).trans (q.first i)

include done in
lemma occupied_subset : occupied M ⊆ Set.range a ∪ (Z ∪ E) := by
  intro x hx
  rcases done.reserve x hx with e|⟨i,hi⟩
  · exact .inr (.inr e)
  rcases q.inside i hi with h|h
  · exact .inl ⟨i,h.symm⟩
  · exact .inr (.inl h)

include done in
lemma support_blue (s : I → Bool) :
    Blue.graph M s ≤ (K ⊔ H) ⊔
      P.allowed (ExitLists.allExits fun i ↦ (M.item i).switch) :=
  (done.blue_supports s).trans (sup_le_sup
    (sup_le le_sup_right (sup_le q.route_le le_sup_right)) le_rfl)

end Approaches
end VTHam.Routing
