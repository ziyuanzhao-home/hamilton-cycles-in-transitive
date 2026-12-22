import VTHam.Orbit.System

/-!
Decoding from a revealed prefix or suffix. For the hidden piece we
specify only the number of the missing endpoint within its name class.
-/
noncomputable section
open scoped Classical

namespace VTHam.Orbit
variable {X C : Type*} {S : System X C} {a K L j h d D i : ℕ}

structure Numbering (S : System X C) (D : ℕ) where
  code : X → Fin D
  recover : ∀ {x y}, S.name x = S.name y → code x = code y → x = y

def hidden (m i j : ℕ) : ℕ := if i+j ≤ m then m-j else 0

def other (m i j : ℕ) : ℕ := if i+j ≤ m then m else 0

namespace System.Event
variable (e : S.Event a K) {u : C → Bool}

def Visible (i j : ℕ) (u : C → Bool) : Prop :=
  ∀ t < e.m, t < hidden e.m i j ∨ hidden e.m i j + j ≤ t →
    S.step u (e.x t) = e.x (t+1)

lemma from_left (vis : e.Visible i j u) (hi : i+j ≤ e.m) :
    S.Follows u e.x (e.m-j) := by
  intro t ht
  exact vis t (by omega) (.inl (by simpa only [hidden, if_pos hi] using ht))

lemma from_right (vis : e.Visible i j u) (hi : ¬ i+j ≤ e.m) :
    S.Follows u (fun t ↦ e.x (j+t)) (e.m-j) := by
  intro t ht
  have h : hidden e.m i j = 0 := if_neg hi
  exact vis (j+t) (by omega) (.inr (by omega))

lemma decode {f : S.Event a K} (hs : S.Short a j) (ha : 0 < a) (no : Numbering S D)
    (hm : e.m = f.m) (hi : i < e.m) (anchor : e.x i = f.x i)
    (edge : no.code (e.x (other e.m i j)) = no.code (f.x (other f.m i j)))
    (he : e.Visible i j u) (hf : f.Visible i j u) : e = f := by
  obtain ⟨w,hw⟩ := e.possible
  obtain ⟨v,hv⟩ := f.possible
  have hl := e.long hs ha
  by_cases hi' : i+j ≤ e.m
  · have hi'' : i+j ≤ f.m := by omega
    have left (t) (ht : t ≤ e.m-j) : e.x t = f.x t :=
      S.follow_same (i := i) (e.from_left he hi') (f.from_left hf hi'') (by omega) (by omega)
        anchor t ht (by omega)
    simp only [other, if_pos hi', if_pos hi''] at edge
    have last : e.x e.m = f.x f.m := by
      apply no.recover _ edge
      rw [← e.close, ← f.close, left 0 (by omega)]
    let d := e.m-j
    have end_eq : d+j = e.m := by dsimp [d]; omega
    have part := hs.unique (S.follow_shift hw d (show d+j ≤ e.m by omega))
        (S.follow_shift hv d (show d+j ≤ f.m by omega))
        (by simpa using left d le_rfl) (by simpa only [end_eq, hm] using last)
    apply e.ext_of_eq hm
    intro t ht
    by_cases h : t ≤ d
    · exact left _ h
    · have eq := part (t-d) (by omega)
      simpa only [show d+(t-d) = t by omega] using eq
  · have hi'' : ¬ i+j ≤ f.m := by omega
    have right (t) (h₁ : j ≤ t) (h₂ : t ≤ e.m) : e.x t = f.x t := by
      have h₀ : e.x (j+(i-j)) = f.x (j+(i-j)) := by rwa [show j+(i-j) = i by omega]
      have eq := S.follow_same (i := i-j) (e.from_right he hi') (f.from_right hf hi'')
        (by omega) (by omega) h₀ (t-j) (by omega) (by omega)
      simpa only [show j+(t-j) = t by omega] using eq
    simp only [other, if_neg hi', if_neg hi''] at edge
    have first : e.x 0 = f.x 0 := by
      apply no.recover _ edge
      rw [e.close, f.close, right e.m (by omega) le_rfl, hm]
    have part := hs.unique (x := e.x) (y := f.x) (u := w) (v := v)
      (fun t ht ↦ hw t (by omega)) (fun t ht ↦ hv t (by omega)) first
      (right j le_rfl (by omega))
    apply e.ext_of_eq hm
    intro t ht
    rcases le_total t j with h | h
    · exact part _ h
    · exact right _ h ht

end System.Event
end VTHam.Orbit
