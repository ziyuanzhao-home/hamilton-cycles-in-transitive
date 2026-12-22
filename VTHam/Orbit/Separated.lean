import VTHam.Orbit.System

/-!
Removing the stopping convention and passing from minimal bad events
to all trajectories.
-/
noncomputable section
open scoped Classical

namespace VTHam.Orbit.System
variable {X C : Type*} {S : System X C} {a j K L : ℕ} {u : C → Bool}

/-- In any run of at most K steps a repeated name is ordinary, and the
two occurrences are less than a steps apart. -/
def Separated (S : System X C) (u : C → Bool) (a K : ℕ) : Prop :=
  ∀ {n x}, S.Follows u x n → 0 < n → n ≤ K →
    S.name (x 0) = S.name (x n) → n < a ∧ S.ordinary (S.name (x 0))

theorem no_repeat (avoid : ∀ e : S.Event a K, u ∉ e.bad) (n : ℕ) :
    ∀ x, S.Follows u x n → a ≤ n → n ≤ K → S.name (x 0) ≠ S.name (x n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x run lo hi close
    let y (t : ℕ) := x (min t n)
    have agree (t) (ht : t ≤ n) : y t = x t := by simp only [y, min_eq_left ht]
    have follow : S.Follows u y n := by
      intro t ht
      rw [agree t ht.le, agree (t+1) ht, run t ht]
    have stop (t) (ht : n ≤ t) : y t = y n := by simp [y, min_eq_right ht]
    have same : S.name (y 0) = S.name (y n) := by
      rwa [agree 0 (by omega), agree n le_rfl]
    have clear (s t : ℕ) (hs : s+a ≤ t) (ht : t < n) : S.name (y s) ≠ S.name (y t) := by
      have r := S.follow_shift follow s (n := t-s) (by omega)
      have h := ih (t-s) (by omega) _ r (by omega) (by omega)
      simpa only [Nat.add_zero, show s+(t-s) = t by omega] using h
    exact avoid ⟨n, y, lo, hi, stop, ⟨u,follow⟩, same, clear⟩ follow

theorem separated (hs : S.Short a j) (small : a ≤ 2*j)
    (avoid : ∀ e : S.Event a K, u ∉ e.bad) : S.Separated u a K := by
  intro n x run pos high close
  have lt : n < a :=
    lt_of_not_ge fun low ↦ no_repeat avoid n x run low high close
  exact hs.local_repeat run pos (by omega) close

theorem run_iterate (S : System X C) (u : C → Bool) (x : X) (n : ℕ) :
    S.Follows u (fun i ↦ (S.step u)^[i] x) n := by
  intro t _
  exact (Function.iterate_succ_apply' _ _ _).symm

theorem Separated.no_close (good : S.Separated u a K)
    (ha : 0 < a) (small : a * a ≤ K) (x : X) (n : ℕ) (hn : 0 < n) (hk : n ≤ K) :
    (S.step u)^[n] x ≠ x := by
  intro ret
  have h := (good (S.run_iterate u x n) hn hk (congrArg S.name ret.symm)).1
  have le : n*a ≤ K := (Nat.mul_le_mul_right a h.le).trans small
  have ret' : (S.step u)^[n*a] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed ret a
  have lt := (good (S.run_iterate u x (n*a)) (Nat.mul_pos hn ha)
    le (congrArg S.name ret'.symm)).1
  exact (Nat.le_mul_of_pos_left a hn).not_gt lt

theorem Separated.gates (good : S.Separated u a K)
    {x : ℕ → X} {m : ℕ} (run : S.Follows u x m)
    {s t : ℕ} (hs : s < t) (ht : t ≤ m) (gap : t-s ≤ K)
    (gate : ¬S.ordinary (S.name (x s))) : S.name (x s) ≠ S.name (x t) := by
  intro he
  have r := S.follow_shift run s (n := t-s) (by omega)
  apply gate
  exact (good r (by omega) gap (by simpa only [Nat.add_zero, Nat.add_sub_of_le hs.le] using he)).2

end VTHam.Orbit.System
