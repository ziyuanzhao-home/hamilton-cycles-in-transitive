import VTHam.Columns.Expansion
import VTHam.Exits.Balls

/-!
Convert the length and ownership estimates for expanded walks into
the bounds used by the exclusion tests.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical

namespace VTHam.Records.Network
variable {V W : Type*} {N : Network V W} {live : W → Bool} {J : SimpleGraph V}

def Avoid (N : Network V W) (live : W → Bool) (R : ℕ → V → V → Prop)
    (l u : ℕ) : Prop :=
  ∀ {a b : V} {U : Set W} {n : ℕ}, N.Trace (fun _ _ ↦ False) a b n 0 U →
    n ≤ 3*U.ncard → l ≤ U.ncard → U.ncard ≤ u →
    (∀ i ∈ U, live i = true) → ¬ R U.ncard b a

structure Inside (N : Network V W) (J : SimpleGraph V) : Prop where
  fixed : N.fixed ≤ J
  all : ∀ i, J.Adj (N.src i) (N.dst i)

lemma Inside.uses (h : N.Inside J) {x y : V} {i : W} (e : N.Uses i x y) : J.Adj x y := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.all i
  · exact (h.all i).symm

lemma Inside.walk (h : N.Inside J) {a b : V} {U : Set W} {n k : ℕ}
    (t : N.Trace (fun _ _ ↦ False) a b n k U) : ∃ p : J.Walk a b, p.length = n := by
  induction t with
  | nil => exact ⟨.nil,rfl⟩
  | mark _ e _ _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨.cons (h.uses e) p,by rw [Walk.length_cons,hp]⟩
  | free e _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨.cons (h.fixed e) p,by rw [Walk.length_cons,hp]⟩
  | jump e => exact e.elim

end VTHam.Records.Network

namespace VTHam.Columns.Expansion
open Orbit Records
variable {X V W C : Type*} {S : Orbit.System X C} {A : Links S}
    {N : Network V W} {v : X → V} {d u m j : ℕ} {live : W → Bool}
    {J : SimpleGraph V} {R : ℕ → V → V → Prop}

lemma excludes [Finite W] (B : Expansion A N v live d u) (hd : 3 ≤ d)
    (inside : N.Inside J) (avoid : N.Avoid live R d m)
    (limit : 4*j*u ≤ m) {x y n t T} (h : A.Chain x y n t T)
    (pos : 0 < n) (short : n ≤ 4*j) (turn : t ≤ n+2) :
    ∃ r, n*d ≤ r ∧ v x ∈ Exits.ball J (v y) (3*r) ∧ ¬ R r (v y) (v x) := by
  obtain ⟨b,U,p,hb,lo,hi,cost⟩ := B.expand h
  have scale : n+2 ≤ U.ncard := by
    have := Nat.mul_le_mul_left n hd
    omega
  have hlen : b ≤ 3 * U.ncard := by omega
  have least : d ≤ U.ncard := (Nat.le_mul_of_pos_left _ pos).trans lo
  have most : U.ncard ≤ m := hi.trans ((Nat.mul_le_mul_right _ short).trans limit)
  obtain ⟨q,hq⟩ := inside.walk p
  exact ⟨U.ncard,lo,⟨q.reverse,by rw [Walk.length_reverse,hq]; exact hlen⟩,
    avoid p hlen least most (fun i e ↦ (hb i e).1)⟩

end VTHam.Columns.Expansion
