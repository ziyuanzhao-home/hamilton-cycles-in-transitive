import VTHam.Columns.Walk
import VTHam.Columns.Runs
import VTHam.Columns.Near

/-!
The deterministic short walk hypotheses are now consequences of the
choice of straight matchings. The number of bits and their settings
do not enter the construction of the exclusion relation.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Columns
open Orbit Records

variable {X C P V W : Type*} {A : Ports P X} {v : X → V}
    {N : Network V W} {J : SimpleGraph V} {live : W → Bool} {F : Turns X C}
    {d a k m : ℕ}

theorem safe [Finite W] (B : Rails A N v live d) (hd : 6 ≤ d)
    (fixed : ∀ w x, N.fixed.Adj (v x) (v (F.F w x)))
    (inside : N.Inside J) (avoid : N.Avoid live (F.Near v J a d) d m)
    (limit : 4*a^3*(A.cap*d) ≤ m) :
    (F.links A).Safe a (a^3) := by
  let E := B.expansion F hd fixed
  constructor
  · intro x n t T h pos short turn
    obtain ⟨r,_,_,ok⟩ := E.excludes (by omega) inside avoid limit h pos short turn
    exact ok (.inl rfl)
  · intro x y n t T h pos short turn eq
    obtain ⟨r,lo,near,ok⟩ := E.excludes (by omega) inside avoid limit h pos short turn
    have lab : F.label y = F.label x := eq.symm
    have no : ¬(a*d ≤ r ∨ ¬F.ordinary (F.label y)) := by
      intro h'
      exact ok (.inr ⟨y,x,rfl,rfl,lab,h'.imp_right (fun e ↦ ⟨e,near⟩)⟩)
    constructor
    · exact lt_of_not_ge (fun e ↦ no (.inl ((Nat.mul_le_mul_right _ e).trans lo)))
    · change F.ordinary (F.label x)
      rw [← lab]
      exact of_not_not (fun e ↦ no (.inr e))

theorem select_long [Finite W] [Finite X] [Finite C] [Finite V]
    (B : Rails A N v live d) (hd : 6 ≤ d) (inj : Function.Injective v)
    (fixed : ∀ w x, N.fixed.Adj (v x) (v (F.F w x)))
    (inside : N.Inside J) (avoid : N.Avoid live (F.Near v J a d) d m)
    (limit : 4*a^3*(A.cap*d) ≤ m) (thin : F.Thin v J a) (rise : F.Rising A)
    (ha : 161 ≤ a) (hl : A.cap ≤ a) (low : a ≤ k) (high : k ≤ 2^(11*a)) :
    ∃ w, Long (F.system A) w a (k^2) := by
  refine long_of_short (safe B hd fixed inside avoid limit) (F.dense A rise)
    (D := 2^(2*a)) ?_ ha hl low high le_rfl
  intro c
  refine le_trans (F.name_size A c) ?_
  by_cases hc : ∃ x, F.label x = c
  · obtain ⟨x,rfl⟩ := hc
    have h := thin.all x
    unfold Turns.sites at h
    rw [Set.ncard_image_of_injective _ inj] at h
    exact le_trans (Set.ncard_le_ncard fun _ e ↦ Eq.symm e) h
  · have emp : {x | F.label x = c} = ∅ := Set.eq_empty_of_forall_notMem (fun x e ↦ hc ⟨x,e⟩)
    rw [emp,Set.ncard_empty]
    exact Nat.zero_le _

#print axioms select_long

end VTHam.Columns
