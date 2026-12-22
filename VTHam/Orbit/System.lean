import Chvatal.LocalLemma.Incidence
import Mathlib.Data.Fintype.Pi

/-!
A step queries the name at its departure vertex. A gate is a name
for which the step has only one possible outcome. The same permutation
of the vertices must be used throughout any one trajectory.
-/
noncomputable section
open scoped Classical

namespace VTHam.Orbit
variable {X C : Type*}

/-- The condition on bits gives both local dependence and recovery of
any queried bit. -/
structure System (X C : Type*) where
  name : X → C
  ordinary : C → Prop
  step : (C → Bool) → Equiv.Perm X
  bit : ∀ u v x, step u x = step v x ↔ (ordinary (name x) → u (name x) = v (name x))

namespace System
variable (S : System X C) {a j K L : ℕ} {u v : C → Bool} {x y : ℕ → X} {m n i : ℕ}

def Follows (u : C → Bool) (x : ℕ → X) (m : ℕ) : Prop :=
  ∀ t < m, S.step u (x t) = x (t+1)

theorem follow_shift (h : S.Follows u x m) (i : ℕ) (hi : i + n ≤ m) :
    S.Follows u (fun t ↦ x (i+t)) n := by
  intro t ht
  simpa only [Nat.add_assoc] using h (i+t) (by omega)

theorem follow_same (hx : S.Follows u x m) (hy : S.Follows u y n)
    (hi : i ≤ m) (hi' : i ≤ n) (hit : x i = y i) :
    ∀ t, t ≤ m → t ≤ n → x t = y t := by
  have aux (d : ℕ) (r : ℕ) (he : r + d = i) : x r = y r := by
    induction d generalizing r with
    | zero => simpa [← he] using hit
    | succ d ih =>
      apply (S.step u).injective
      rw [hx r (by omega), hy r (by omega)]
      exact ih _ (by omega)
  intro t ht ht'
  induction t with
  | zero => exact aux i 0 (by omega)
  | succ t ih => rw [← hx t ht, ← hy t ht', ih (by omega) (by omega)]

/-- Only properties of walks of at most twice the hidden length enter
the counting argument. -/
structure Short (a j : ℕ) : Prop where
  unique : ∀ {u v x y}, S.Follows u x j → S.Follows v y j →
    x 0 = y 0 → x j = y j → ∀ t ≤ j, x t = y t
  local_repeat : ∀ {u x n}, S.Follows u x n → 0 < n → n ≤ 2 * j →
    S.name (x 0) = S.name (x n) → n < a ∧ S.ordinary (S.name (x 0))

def Dense (L : ℕ) : Prop :=
  ∀ {u x}, S.Follows u x L → ∃ t < L, S.ordinary (S.name (x t))

/-- A possible bad trajectory, stopped at its last vertex. Unused bits
of a witnessing assignment do not distinguish two such events. -/
structure Event (a K : ℕ) where
  m : ℕ
  x : ℕ → X
  low : a ≤ m
  high : m ≤ K
  stop : ∀ t, m ≤ t → x t = x m
  possible : ∃ u, S.Follows u x m
  close : S.name (x 0) = S.name (x m)
  clear : ∀ s t, s + a ≤ t → t < m → S.name (x s) ≠ S.name (x t)

variable {S} (e : S.Event a K)
namespace Event

theorem ext_of_eq {f : S.Event a K} (he : e.m = f.m)
    (hx : ∀ t ≤ e.m, e.x t = f.x t) : e = f := by
  have h : e.x = f.x := by
    funext t
    obtain h | h := le_total t e.m
    · exact hx t h
    · rw [e.stop t h, f.stop t (he ▸ h), ← he]
      exact hx _ le_rfl
  cases e
  cases f
  congr

instance finite [Finite X] : Finite (S.Event a K) := by
  let code : S.Event a K → Fin (K+1) × (Fin (K+1) → X) :=
    fun p ↦ (⟨p.m, Nat.lt_succ_of_le p.high⟩, fun i ↦ p.x i)
  apply Finite.of_injective code
  intro p q eq
  have hm : p.m = q.m := congrArg (fun z ↦ z.1.val) eq
  apply p.ext_of_eq hm
  intro t ht
  exact congrArg (fun z ↦ z.2 ⟨t, Nat.lt_succ_of_le (ht.trans p.high)⟩) eq

theorem long (hs : S.Short a j) (ha : 0 < a) : 2*j < e.m := by
  obtain ⟨u, hu⟩ := e.possible
  by_contra! small
  exact (hs.local_repeat hu (ha.trans_le e.low) small e.close).1.not_ge e.low

def read (t : ℕ) : C := S.name (e.x t)

def scope : Finset C :=
  ((Finset.range e.m).image e.read).filter S.ordinary

lemma in_scope {c : C} :
    c ∈ e.scope ↔ (∃ t < e.m, e.read t = c) ∧ S.ordinary c := by
  simp [scope]

lemma scope_card : e.scope.card ≤ K := by
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
    ((Finset.card_range _).le.trans e.high))

def bad : Set (C → Bool) := {u | S.Follows u e.x e.m}

lemma change {u v : C → Bool} (h : u ∈ e.bad)
    (same : ∀ c ∈ e.scope, u c = v c) : v ∈ e.bad := by
  intro t ht
  rw [← h t ht]
  apply Eq.symm
  exact (S.bit _ _ _).mpr fun hb ↦ same _ (e.in_scope.mpr ⟨⟨t, ht, rfl⟩, hb⟩)

lemma read_equal {u v : C → Bool} (hu : u ∈ e.bad) (hv : v ∈ e.bad) :
    ∀ c ∈ e.scope, u c = v c := by
  intro c hc
  obtain ⟨⟨t, ht, rfl⟩, hb⟩ := e.in_scope.mp hc
  exact (S.bit _ _ _).mp ((hu t ht).trans (hv t ht).symm) hb

end Event
end System
end VTHam.Orbit
