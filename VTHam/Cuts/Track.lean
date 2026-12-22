import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Set.Card

/-!
A direction-free way to choose cut intervals. A state is an oriented
traversal of a matching edge. Moving one step advances around a cycle.
Reversing a state gives the opposite traversal of the same edge.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Cuts

structure Track (X E : Type*) where
  next : X → X
  one : Function.Injective next
  flip : X → X
  undo : Function.Involutive flip
  back : ∀ x, next (flip (next x)) = flip x
  fixed : ∀ x, flip x ≠ x
  step : ∀ x, next x ≠ flip x
  edge : X → E
  mirror : ∀ x, edge (flip x) = edge x
  identify : ∀ x y, edge x = edge y → x = y ∨ x = flip y

namespace Track
variable {X E : Type*} (T : Track X E) {a b i j m p k : ℕ} {x y : X}

def go (x : X) (n : ℕ) := T.next^[n] x

@[simp] lemma zero (x : X) : T.go x 0 = x := rfl

lemma plus (x : X) (i j) : T.go x (i+j) = T.go (T.go x i) j := by
  unfold go
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma succ (x : X) (i) : T.go x (i+1) = T.next (T.go x i) :=
  Function.iterate_succ_apply' _ _ _

lemma from_next (x : X) (i) : T.go x (i+1) = T.go (T.next x) i :=
  Function.iterate_succ_apply _ _ _

lemma go_one (n) : Function.Injective (fun x ↦ T.go x n) :=
  T.one.iterate _

lemma reversed (x : X) (n : ℕ) : T.go (T.flip (T.go x n)) n = T.flip x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [T.from_next (T.flip _), T.succ x, T.back, ih]

/-- An alternating cycle cannot traverse a matching edge in both
directions. An even gap would fix a matching edge orientation. An
odd gap would require the next step to reverse its orientation. -/
lemma no_flip (x : X) (n : ℕ) : T.go x n ≠ T.flip x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    match n with
    | 0 => exact (T.fixed x).symm
    | 1 => exact T.step x
    | n+2 =>
      intro eq
      have h : T.next (T.go (T.next x) n) = T.next (T.flip (T.next x)) := by
        rw [T.back, ← eq, T.succ x (n+1), T.from_next x n]
      exact ih n (by omega) (T.next x) (T.one h)

def Long (k : ℕ) : Prop := ∀ x, ∀ n, 0 < n → n ≤ k → T.go x n ≠ x

lemma neq_of_lt (long : T.Long k) (x) (h : i < j) (hj : j ≤ k) :
    T.edge (T.go x i) ≠ T.edge (T.go x j) := by
  intro eq
  have e := T.identify _ _ eq.symm
  rw [show T.go x j = T.go (T.go x i) (j-i) by rw [← T.plus, Nat.add_sub_of_le h.le]] at e
  exact e.elim (long _ _ (by omega) (by omega)) (T.no_flip _ _)

lemma distinct (long : T.Long k) (x) (hi : i ≤ k) (hj : j ≤ k)
    (eq : T.edge (T.go x i) = T.edge (T.go x j)) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · exact (T.neq_of_lt long x e hj eq).elim
  · exact e
  · exact (T.neq_of_lt long x e hi eq.symm).elim

lemma forward (e : T.go x i = T.go y j) (hp : j ≤ p) :
    T.go x (i+(p-j)) = T.go y p := by
  rw [T.plus, e, ← T.plus, Nat.add_sub_of_le hp]

lemma backward (e : T.go x i = T.go y j) (hp : p ≤ j) (gap : j-p ≤ i) :
    T.go x (i-(j-p)) = T.go y p := by
  apply T.go_one (j-p)
  change T.go (T.go _ _) _ = T.go (T.go _ _) _
  rw [← T.plus, ← T.plus, Nat.sub_add_cancel gap, Nat.add_sub_of_le hp, e]

lemma forward_flip (e : T.go x i = T.flip (T.go y j)) (hp : p ≤ j) :
    T.go x (i+(j-p)) = T.flip (T.go y p) := by
  rw [T.plus, e, show T.go y j = T.go (T.go y p) (j-p) by
    rw [← T.plus, Nat.add_sub_of_le hp], T.reversed]

lemma backward_flip (e : T.go x i = T.flip (T.go y j)) (hp : j ≤ p) (gap : p-j ≤ i) :
    T.go x (i-(p-j)) = T.flip (T.go y p) := by
  apply T.go_one (p-j)
  change T.go (T.go _ _) _ = T.go (T.flip (T.go _ _)) _
  rw [← T.plus, Nat.sub_add_cancel gap, e,
    show T.go y p = T.go (T.go y j) (p-j) by
      rw [← T.plus, Nat.add_sub_of_le hp], T.reversed]

/-- If a window meets the middle third of a threefold window, all
of its edges belong to the larger one, in one direction or the other. -/
lemma contained (mid : m ≤ i) (lo : i < 2*m) (hj : j < m)
    (hit : T.edge (T.go x i) = T.edge (T.go y j)) (hp : p < m) :
    ∃ b < 3*m, T.edge (T.go x b) = T.edge (T.go y p) := by
  rcases T.identify _ _ hit with eq | eq
  · rcases le_total j p with h | h
    · exact ⟨i+(p-j), by omega, congrArg T.edge (T.forward eq h)⟩
    · exact ⟨i-(j-p), by omega, congrArg T.edge (T.backward eq h (by omega))⟩
  · rcases le_total p j with h | h
    · exact ⟨i+(j-p), by omega, by rw [T.forward_flip eq h, T.mirror]⟩
    · exact ⟨i-(p-j), by omega, by rw [T.backward_flip eq h (by omega), T.mirror]⟩

end Track
end VTHam.Cuts
