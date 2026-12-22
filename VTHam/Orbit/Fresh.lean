import VTHam.Orbit.System

/-!
Place one query in each of a number of disjoint windows. There is a
buffer of length a between successive windows, and at both ends.
This discards a few queries in exchange for complete separation.
-/
noncomputable section
open scoped Classical

namespace VTHam.Orbit
variable {X C : Type*} {S : System X C} {a K L j h d : ℕ}

namespace System.Event
variable (e : S.Event a K)

/-- The selected names are queried, but none of them is read by a step
outside the hidden interval. -/
structure Fresh (d j h : ℕ) where
  name : Fin h → C
  inj : Function.Injective name
  inside : ∀ i, name i ∈ e.scope
  outside : ∀ t < e.m, t < d ∨ d+j ≤ t → ∀ i, e.read t ≠ name i

theorem fresh (dense : S.Dense L) (space : a + h * (L+a) ≤ j)
    (hm : d + j ≤ e.m) : Nonempty (e.Fresh d j h) := by
  obtain ⟨u,hu⟩ := e.possible
  let start (i : Fin h) := d + a + i.val * (L+a)
  have limit (i : Fin h) : start i + L + a ≤ d + j := by
    have hh := Nat.mul_le_mul_right (L+a) (show i.val + 1 ≤ h from i.isLt)
    rw [Nat.succ_mul] at hh
    dsimp only [start]
    omega
  have get (i : Fin h) : ∃ t, start i ≤ t ∧ t < start i + L ∧ S.ordinary (e.read t) := by
    have hi := limit i
    obtain ⟨t,ht,ho⟩ := dense (S.follow_shift hu (start i) (by omega))
    exact ⟨start i + t, by omega, by omega, ho⟩
  choose t lo hi ho using get
  have top (i) : t i < e.m := by have := hi i; have := limit i; omega
  have sep (i r : Fin h) (hir : i < r) : e.read (t i) ≠ e.read (t r) := by
    have hh := Nat.mul_le_mul_right (L+a) (show i.val + 1 ≤ r.val from hir)
    rw [Nat.succ_mul] at hh
    have h₁ := hi i
    have h₂ := lo r
    dsimp only [start] at h₁ h₂
    exact e.clear _ _ (by omega) (top r)
  refine ⟨⟨fun i ↦ e.read (t i), ?_, ?_, ?_⟩⟩
  · intro i r eq
    rcases lt_trichotomy i r with h | h | h
    · exact False.elim (sep i r h eq)
    · exact h
    · exact False.elim (sep r i h eq.symm)
  · intro i
    exact e.in_scope.mpr ⟨⟨t i, top i, rfl⟩, ho i⟩
  · rintro s hs (hs'|hs') i
    · have h₁ := lo i
      dsimp only [start] at h₁
      exact e.clear _ _ (by omega) (top i)
    · have h₁ := hi i
      have h₂ := limit i
      exact (e.clear _ _ (by omega) hs).symm

namespace Fresh
variable {e} (f : e.Fresh d j h)

/-- Store arbitrary data on the selected names. -/
def paint (w : ↥e.bad) (b : Fin h → Bool) (c : C) : Bool :=
  if hc : ∃ i, f.name i = c then b hc.choose else w.val c

theorem recover (w : ↥e.bad) (b : Fin h → Bool) (i : Fin h) :
    f.paint w b (f.name i) = b i := by
  have hc : ∃ r, f.name r = f.name i := ⟨i,rfl⟩
  rw [paint, dif_pos hc, f.inj hc.choose_spec]

theorem preserve (w : ↥e.bad) (b : Fin h → Bool) (t) (ht : t < e.m)
    (out : t < d ∨ d + j ≤ t) :
    S.step (f.paint w b) (e.x t) = e.x (t+1) := by
  rw [← w.property t ht]
  apply (S.bit _ _ _).mpr
  intro _
  exact dif_neg (show ¬∃ i, f.name i = e.read t from
    fun ⟨i,hi⟩ ↦ f.outside t ht out i hi.symm)

theorem decode {w z : ↥e.bad} {b c : Fin h → Bool}
    (he : f.paint w b = f.paint z c) : w = z ∧ b = c := by
  constructor
  · apply Subtype.ext
    funext k
    by_cases hk : ∃ i, f.name i = k
    · obtain ⟨i, rfl⟩ := hk
      exact e.read_equal w.property z.property _ (f.inside i)
    · simpa only [paint, dif_neg hk] using congrFun he k
  · funext i
    rw [← f.recover w b, he, f.recover]

end Fresh
end System.Event
end VTHam.Orbit
