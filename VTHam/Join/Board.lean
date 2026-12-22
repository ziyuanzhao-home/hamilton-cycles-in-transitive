import VTHam.Join.Panels
import VTHam.Columns.Cycles

/-!
# The compressed fixed graph

It is enough to add the two constant settings of all ordinary bits.
At an ordinary vertex one incidence has already been used in the
fixed paths, so the resulting degree is at most three.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns
open scoped Classical

variable {V X C P : Type*} {K L R : SimpleGraph V} {T E B : Set V}
  {r : V → ℕ} {c : ℕ} {F : Turns X C} {v : X → V}
  {O : (C → Bool) → SimpleGraph V}

/-- Both possible ordinary matchings and all fixed pairs. -/
def board (L : SimpleGraph V) (O : (C → Bool) → SimpleGraph V) : SimpleGraph V :=
  L ⊔ (O (fun _ => false) ⊔ O (fun _ => true))

lemma board_fixed (L : SimpleGraph V) (O : (C → Bool) → SimpleGraph V) :
    L ≤ board L O := le_sup_left

lemma board_edges (marked : ∀ w, Marked F w v (O w)) (w : C → Bool) (x : X) :
    (board L O).Adj (v x) (v (F.F w x)) := by
  let z : C → Bool := fun _ => w (F.label x)
  have edge := (marked z).edge x
  rw [(F.bit z w x).mpr (fun _ => rfl)] at edge
  apply Or.inr
  unfold z at edge
  cases h : w (F.label x) <;> rw [h] at edge
  · exact .inl edge
  · exact .inr edge

lemma board_cover (marked : ∀ w, Marked F w v (O w)) (w : C → Bool) :
    O w ≤ board L O := by
  intro x y e
  obtain ⟨i,rfl,rfl⟩ := (marked w).only e
  exact board_edges marked w i

lemma Panel.board_degree (a : Panel r c R K L B T E)
    (marked : ∀ w, Marked F w v (O w)) (one : Function.Injective v)
    (terms : range v = E) (x : V) : ((board L O).neighborSet x).ncard ≤ 3 := by
  suffices valency (board L O) x ≤ (3 : ℤ) by
    unfold valency at this
    exact_mod_cast this
  have h₁ := valency_sup_le L (O (fun _ => false) ⊔ O (fun _ => true)) x
  have h₂ := valency_sup_le (O (fun _ => false)) (O (fun _ => true)) x
  have h := a.small x
  unfold board
  by_cases hx : x ∈ range v
  · have e : x ∈ T ∪ E := .inr (terms ▸ hx)
    have z (w) : valency (O w) x ≤ 1 := by
      unfold valency
      exact_mod_cast (marked w).degree one x
    have h₃ := z (fun _ => false)
    have h₄ := z (fun _ => true)
    rw [mass,ite_eq_left e] at h
    unfold mass at h
    split at h <;> omega
  · have z (w) : valency (O w) x = 0 := by simp [valency,(marked w).off hx]
    have h₃ := z (fun _ => false)
    have h₄ := z (fun _ => true)
    have bound : valency L x ≤ 2 := by
      unfold valency
      exact_mod_cast a.degree x
    omega

/-- Construct the whole junction over the same port and endpoint
types as the rest of the proof. -/
def Panel.toBoard (a : Panel r c R K L B T E)
    {D : OrderData P} {F : Turns X C} {v : X → V} {p : P → V}
    (vp : Function.Injective v) (pp : Function.Injective p)
    (ev : range v = E) (tp : range p = T) (cc : D.cap = c)
    (rr : ∀ i, D.rank i = r (p i))
    (pair : ∀ w x, ¬F.ordinary (F.label x) → R.Adj (v x) (v (F.F w x))) :
    Junction D F v p K (board L O) B :=
  a.junction vp pp ev tp cc rr pair (board_fixed _ _)

end VTHam.Join.Cancel
