import VTHam.Columns.Turns
import VTHam.Exits.Balls

/-!
The relation attached to each length in the last sampling round.
For short distances on a gate use just its part in the relevant ball.
For longer distances the whole name class already fits in the budget.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns

variable {X C V : Type*} {a d r : ℕ}

lemma short_gate_bound (hr : 16 ≤ r) : 500*(1+3*r)+1 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

lemma name_bound (ha : 0 < a) (hd : 3 ≤ d) (h : a*d ≤ r) :
    2^(2*a) + 1 ≤ 2^r := by
  have l := Nat.mul_le_mul_left a hd
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*a+1 ≤ r by omega)
  rw [pow_succ] at p
  have : 0 < 2^(2*a) := by positivity
  omega

namespace Turns
variable (F : Turns X C) (v : X → V) (J : SimpleGraph V)

def sites (x : X) : Set V := v '' {y | F.label x = F.label y}

def Near (a d r : ℕ) (y z : V) : Prop :=
  y = z ∨ ∃ x x', v x = y ∧ v x' = z ∧ F.label x = F.label x' ∧
    (a*d ≤ r ∨ (¬F.ordinary (F.label x) ∧ z ∈ Exits.ball J y (3*r)))

lemma near_symm {y z} (h : F.Near v J a d r y z) : F.Near v J a d r z y := by
  rcases h with eq|⟨x,x',e,e',he,h⟩
  · exact .inl eq.symm
  refine .inr ⟨x',x,e',e,he.symm,?_⟩
  rcases h with h|⟨gate,p,hp⟩
  · exact .inl h
  · exact .inr ⟨by rwa [← he],p.reverse,by rw [Walk.length_reverse]; exact hp⟩

structure Thin (a : ℕ) : Prop where
  all : ∀ x, (F.sites v x).ncard ≤ 2^(2*a)
  gate : ∀ x, ¬ F.ordinary (F.label x) → ∀ s,
    (F.sites v x ∩ Exits.ball J (v x) s).ncard ≤ 500*(1+s)

variable {F v J}

lemma Thin.count [Finite V] (thin : F.Thin v J a) (one : Function.Injective v)
    (ha : 0 < a) (hd : 3 ≤ d) (hr : 16 ≤ r) (y) :
    {z | F.Near v J a d r y z}.ncard ≤ 2^r := by
  let B := {z | F.Near v J a d r y z}
  by_cases outside : B ⊆ {y}
  · have h := Set.ncard_le_ncard outside
    rw [Set.ncard_singleton] at h
    exact h.trans (Nat.succ_le_of_lt (by positivity))
  obtain ⟨z,hz,ne⟩ := Set.not_subset.mp outside
  have hy : ∃ x, v x = y := by
    rcases hz with eq|⟨x,_,e,_⟩
    · exact (ne eq.symm).elim
    · exact ⟨x,e⟩
  obtain ⟨x,rfl⟩ := hy
  by_cases h : a*d ≤ r
  · have s : B ⊆ insert (v x) (F.sites v x) := by
      rintro w (eq|⟨i,k,hi,hk,lab,_⟩)
      · exact .inl eq.symm
      · obtain rfl := one hi
        exact .inr ⟨k,lab,hk⟩
    exact (Set.ncard_le_ncard s).trans ((Set.ncard_insert_le _ _).trans
      ((Nat.add_le_add_right (thin.all x) 1).trans (name_bound ha hd h)))
  · have gate : ¬F.ordinary (F.label x) := by
      rcases hz with eq|⟨i,k,hi,_,_,he⟩
      · exact (ne eq.symm).elim
      · rw [← one hi]
        exact (he.resolve_left h).1
    have s : B ⊆ insert (v x) (F.sites v x ∩ Exits.ball J (v x) (3*r)) := by
      rintro w (eq|⟨i,k,hi,hk,lab,he⟩)
      · exact .inl eq.symm
      · have lab' : F.label x = F.label k := by rwa [← one hi]
        exact .inr ⟨⟨k,lab',hk⟩,(he.resolve_left h).2⟩
    exact (Set.ncard_le_ncard s).trans ((Set.ncard_insert_le _ _).trans
      ((Nat.add_le_add_right (thin.gate x gate (3*r)) 1).trans (short_gate_bound hr)))

end Turns
end VTHam.Columns
