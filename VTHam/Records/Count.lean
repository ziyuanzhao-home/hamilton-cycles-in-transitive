import VTHam.Records.Reports
import Mathlib.Tactic.Ring

/-!
The only exponential contribution of a jump is paid once. Forward
and backward marked steps have distinct prices. At each step the five
possibilities include stopping, so the bound also covers shorter reads.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Records.Network.Direction
open Routing

variable {V W : Type*} [Finite V] [Finite W] {N : Network V W}
    {D : N.Direction} {R : V → V → Prop} {Z : Set V} {t C J : ℕ}

structure Bounds (D : N.Direction) (R : V → V → Prop)
    (Z : Set V) (t C J : ℕ) : Prop where
  scale : 0 < t
  pos : 0 < C
  jump : 0 < J
  fixed : ∀ x, (N.fixed.neighborSet x).ncard ≤ C
  partners : ∀ x, {y | R x y}.ncard ≤ J
  forward : D.small Z (C*t^24)
  backward : ∀ x, (N.inc x).ncard ≤ C*t^32

def Total (D : N.Direction) (R : V → V → Prop)
    (Z : Set V) (t C J n : ℕ) : Prop :=
  ∀ x j b, (D.reports R Z x n j b).ncard ≤ (5*C)^n * J^j * t^b

variable {n : ℕ}

lemma count_marked (ih : D.Total R Z t C J n) (x : V) (j b p : ℕ)
    {I : Set W} (hi : I.ncard ≤ C*t^p) :
    (D.markedReports R Z x n j b p I).ncard ≤ C * ((5*C)^n * J^j * t^b) := by
  unfold markedReports
  split
  · simp
  next h =>
    have hp : p ≤ b := by omega
    calc
      _ ≤ ((5*C)^n * J^j * t^(b-p)) * I.ncard :=
        collect_card _ _ fun i _ ↦ le_trans Set.ncard_image_le (ih _ _ _)
      _ ≤ ((5*C)^n * J^j * t^(b-p)) * (C*t^p) := Nat.mul_le_mul_left _ hi
      _ = C * ((5*C)^n * J^j * (t^(b-p) * t^p)) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hp]

lemma count_jump (h : D.Bounds R Z t C J) (ih : D.Total R Z t C J n)
    (x : V) (j b : ℕ) :
    (D.jumpReports R Z x n j b).ncard ≤ C * ((5*C)^n * J^j * t^b) := by
  unfold jumpReports
  split
  · simp
  next hj =>
    calc
      _ ≤ ((5*C)^n * J^(j-1) * t^b) * {y | R x y}.ncard := collect_card _ _ fun _ _ ↦ ih _ _ _
      _ ≤ ((5*C)^n * J^(j-1) * t^b) * J := Nat.mul_le_mul_left _ (h.partners x)
      _ = (5*C)^n * (J^(j-1)*J) * t^b := by ring
      _ ≤ _ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
        exact Nat.le_mul_of_pos_left _ h.pos

private lemma five {A : Type*} [Finite A] {S U V W Y F : Set A} {p : ℕ}
    (sub : S ⊆ U ∪ V ∪ W ∪ Y ∪ F)
    (hu : U.ncard ≤ p) (hv : V.ncard ≤ p) (hw : W.ncard ≤ p)
    (hy : Y.ncard ≤ p) (hf : F.ncard ≤ p) : S.ncard ≤ 5*p := by
  have a := Set.ncard_le_ncard sub
  have b := Set.ncard_union_le (U ∪ V ∪ W ∪ Y) F
  have c := Set.ncard_union_le (U ∪ V ∪ W) Y
  have d := Set.ncard_union_le (U ∪ V) W
  have e := Set.ncard_union_le U V
  omega

theorem total (h : D.Bounds R Z t C J) (n : ℕ) : D.Total R Z t C J n := by
  have ht := h.scale
  have hc := h.pos
  have hj := h.jump
  induction n with
  | zero =>
    intro x j b
    have le := Set.ncard_le_ncard (D.nil_only R Z x j b)
    rw [Set.ncard_singleton] at le
    exact le.trans (Nat.succ_le_of_lt (by positivity))
  | succ n ih =>
    intro x j b
    rw [show (5*C)^(n+1) * J^j * t^b = 5 * (C * ((5*C)^n * J^j * t^b)) by
      rw [pow_succ]; ring]
    refine five (D.steps R Z x n j b) ?_ ?_
      (count_jump h ih x j b) (count_marked ih x j b _ (h.forward x))
      (count_marked ih x j b _ (h.backward x))
    · rw [Set.ncard_singleton]
      exact Nat.succ_le_of_lt (by positivity)
    · unfold plainReports
      rw [Nat.mul_comm C]
      exact le_trans (collect_card _ _ (fun _ _ ↦ ih _ _ _))
        (Nat.mul_le_mul_left _ (h.fixed x))

end VTHam.Records.Network.Direction
