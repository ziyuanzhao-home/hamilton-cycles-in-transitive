import VTHam.Join.Cancellation
import VTHam.Exits.Blue

/-!
# Absorbing the released part of the reserve

Use the actual temporary switch graph as the blue graph, including the
first edge of each access. A red copy of the ordinary cut matching cancels
the degree-one contribution at every root. This charges exactly the edges
of the three-step auxiliary routes without constructing any virtual edge.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph Chvatal.Access
open VTHam.Exits
open VTHam.Layers.Paper
open scoped Classical

variable {V I K : Type*} [Fintype V] [Fintype K] {G C R : SimpleGraph V}
    {r : I → V} {E Z : Set V} {M : Prepared G r E}
    {J : K → SimpleGraph V} {σ : V → ℝ}

lemma perfect_valency {S : Set V} (supp : C.support = S)
    (matching : ∀ x, (C.neighborSet x).ncard ≤ 1) :
    valency C = mass S := by
  funext v
  rw [← supp,valency,mass]
  split
  next h =>
    have hh := (C.degree_pos_iff_mem_support v).mpr h
    rw [← ncard_neighborSet] at hh
    have := matching v
    omega
  next h =>
    have hh := (C.degree_eq_zero_iff_notMem_support v).mpr h
    rw [← ncard_neighborSet] at hh
    simp [hh]

omit [Fintype V] in
lemma Cross.sub {D H : SimpleGraph V} (h : Cross σ H) (le : D ≤ H) : Cross σ D :=
  fun _ _ e => h (le e)

lemma reserve_degree (s : I → Bool) (hR : valency R = mass Z)
    (hC : valency C = mass (Set.range r)) (apart : Disjoint Z (Set.range r))
    (inside : ∀ v, v ∉ Set.range r → v ∉ M.remaining → v ∈ Z) :
    (fun v => valency R v + valency R v + valency C v - valency (Blue.graph M s) v) =
      fun v => 2 * mass (Z ∩ M.remaining) v := by
  funext v
  rw [hR,hC,valency,Blue.degree]
  by_cases hr : v ∈ Set.range r
  · have hz := Set.disjoint_right.mp apart hr
    simp [mass,hr,hz]
  by_cases hm : v ∈ M.remaining
  · by_cases hz : v ∈ Z <;> simp [mass,hr,hm,hz]
  · have hz := inside v hr hm
    simp [mass,hr,hm,hz]

/-- A common multiplicity budget of four on every support suffices.
The temporary switch state is arbitrary. -/
theorem reserve_paid (s : I → Bool) (hR : valency R = mass Z)
    (hC : valency C = mass (Set.range r)) (apart : Disjoint Z (Set.range r))
    (inside : ∀ v, v ∉ Set.range r → v ∉ M.remaining → v ∈ Z)
    (cross : Cross σ (⨆ j, J j))
    (ref : R ≤ ⨆ j, J j) (cut : C ≤ ⨆ j, J j) (blue : Blue.graph M s ≤ ⨆ j, J j) :
    Paid (signed σ (fun v => 2 * mass (Z ∩ M.remaining) v)) J (fun _ => 4) := by
  have hr := paid_one (cross.sub ref) ref
  have hc := paid_one (cross.sub cut) cut
  have hb := paid_one (cross.sub blue) blue
  rw [← reserve_degree s hR hC apart inside,signed_sub,signed_add,signed_add]
  exact ((hr.add hr).add hc).sub hb

/-- The non-frozen outside vertices have two separate copies. -/
def twin (Z : Set V) (x : Z × Bool) : V := x.1.val

omit [Fintype V] in
lemma copies_twin (S : Set V) [Fintype S] :
    copies (twin S) = fun v => 2 * mass S v := by
  rw [← copies_subtype S]
  funext v
  simp [copies,twin,Fintype.sum_prod_type,two_mul,sum_add_distrib]

theorem reserve_cut (s : I → Bool) (hR : valency R = mass Z)
    (hC : valency C = mass (Set.range r)) (apart : Disjoint Z (Set.range r))
    (inside : ∀ v, v ∉ Set.range r → v ∉ M.remaining → v ∈ Z)
    (hs : ∀ v, σ v = 1 ∨ σ v = -1)
    (cross : Cross σ (⨆ j, J j))
    (ref : R ≤ ⨆ j, J j) (cut : C ≤ ⨆ j, J j) (blue : Blue.graph M s ≤ ⨆ j, J j)
    (F : V → ℝ) :
    |∑ i, σ (twin (Z ∩ M.remaining) i) * F (twin (Z ∩ M.remaining) i)| ≤
      ∑ j, (4 : ℝ) * price (J j) F := by
  have h := reserve_paid s hR hC apart inside cross ref cut blue
  simpa using h.on_copies hs (twin (Z ∩ M.remaining)) (copies_twin _) F

end VTHam.Join.Cancel
