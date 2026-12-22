import VTHam.Join.Reserve
import VTHam.Routing.Wire

/-! # Supplying the reserve estimate directly from the selected routes -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Chvatal Chvatal.Access
open VTHam.Exits VTHam.Routing
open scoped Classical

variable {V I K : Type*} [Fintype V] [Fintype K]
    {G C R H A : SimpleGraph V} {r z : I → V} {E Z : Set V}
    {M : Prepared G r E} {t : ℕ} {P : Fifteen G Z E t}
    {J : K → SimpleGraph V} {σ : V → ℝ}

/-- The switch state is only used inside the proof. No particular state
is imposed on the joining step or on the output. -/
theorem wired_paid (q : Approaches G H A Z r z) (done : Wired q.e P M)
    (hR : valency R = mass (Z ∪ E)) (hC : valency C = mass (Set.range r))
    (apart : Disjoint (Z ∪ E) (Set.range r))
    (cross : Cross σ (⨆ j, J j)) (ref : R ≤ ⨆ j, J j) (cut : C ≤ ⨆ j, J j)
    (access : A ≤ ⨆ j, J j) (switches : H ≤ ⨆ j, J j)
    (paths : P.allowed (ExitLists.allExits fun i => (M.item i).switch) ≤ ⨆ j, J j) :
    Paid (signed σ (fun v => 2 * mass ((Z ∪ E) ∩ M.remaining) v)) J (fun _ => 4) := by
  refine reserve_paid (M := M) (fun _ => false) hR hC apart ?_ cross ref cut ?_
  · intro v hv hn
    exact (q.occupied_subset done (show v ∈ occupied M from hn)).resolve_left hv
  · exact (q.support_blue done _).trans (sup_le (sup_le access switches) paths)

end VTHam.Join.Cancel
