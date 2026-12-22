import VTHam.Orbit.System
import Mathlib.Data.Set.Pairwise.Basic

/-!
Two opposite traversals count as a repeated link.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Orbit

variable {X C : Type*} {S : System X C}

structure Links (S : System X C) where
  D : X → X
  back : Function.Involutive D
  free : ∀ x, D x ≠ x
  label : X → C
  label_start : ∀ x, label (D x) = S.name x
  label_end : ∀ u x, label (S.step u x) = S.name x
  turn_ne : ∀ u x, D x ≠ S.step u x

namespace Links
variable (A : Links S) {a j n m r t : ℕ}

def key (x : X) : Set X := {x,A.D x}

lemma equal_keys {x y : X} (e : A.key x = A.key y) : x = y ∨ A.D x = y := by
  have h : y ∈ A.key x := by rw [e]; exact Set.mem_insert _ _
  exact h.elim (fun h ↦ .inl h.symm) (fun h ↦ .inr (Set.mem_singleton_iff.mp h).symm)

lemma reverse_key (x : X) : A.key (A.D x) = A.key x := by
  unfold key
  rw [A.back, Set.pair_comm]

/-- The support is an upper bound on the set of links used. -/
inductive Chain : X → X → ℕ → ℕ → Set (Set X) → Prop where
  | nil (x) : Chain x x 0 0 ∅
  | link (x) : Chain x (A.D x) 1 0 {A.key x}
  | turn (u x) : Chain (A.D x) (S.step u x) 0 1 ∅
  | rev {x y n m T} : Chain x y n m T → Chain y x n m T
  | join {x y z n m p q T U} :
      Chain x y n m T → Chain y z p q U → Disjoint T U →
      Chain x z (n+p) (m+q) (T ∪ U)
  | enlarge {x y n m T U} : Chain x y n m T → T ⊆ U → Chain x y n m U

structure Safe (a j : ℕ) : Prop where
  open_end : ∀ {x n m T}, A.Chain x x n m T →
    0 < n → n ≤ 4*j → m ≤ n+2 → False
  end_labels : ∀ {x y n m T}, A.Chain x y n m T →
    0 < n → n ≤ 4*j → m ≤ n+2 → A.label x = A.label y →
    n < a ∧ S.ordinary (A.label x)

variable {A} {u : C → Bool} {x : ℕ → X}

lemma forward_turn (A : Links S) (run : S.Follows u x n) (i) (hi : i < n) :
    A.Chain (A.D (x i)) (x (i+1)) 0 1 ∅ := by
  rw [← run i hi]
  exact .turn u _

lemma one_step (A : Links S) (run : S.Follows u x n) (i) (hi : i < n) :
    A.Chain (x i) (x (i+1)) 1 1 {A.key (x i)} := by
  exact ((Chain.link (A := A) (x i)).join (A.forward_turn run i hi) (disjoint_empty _)).enlarge
    (by simp)

def keys (A : Links S) (x : ℕ → X) (r t : ℕ) : Set (Set X) :=
  {c | ∃ s, r ≤ s ∧ s < t ∧ A.key (x s) = c}

def Clean (A : Links S) (x : ℕ → X) (t : ℕ) : Prop :=
  ∀ i k, i < k → k < t → A.key (x i) ≠ A.key (x k)

lemma Clean.end_fresh (h : A.Clean x (t+1)) (r) :
    A.key (x t) ∉ A.keys x r t := by
  rintro ⟨s,_,hs,eq⟩
  exact h _ _ hs (by omega) eq

lemma segment (run : S.Follows u x n) (cl : A.Clean x t) (hr : r ≤ t) (ht : t ≤ n) :
    A.Chain (x r) (x t) (t-r) (t-r) (A.keys x r t) := by
  induction t, hr using Nat.le_induction with
  | base =>
    rw [Nat.sub_self]
    exact (Chain.nil (A := A) _).enlarge (Set.empty_subset _)
  | succ t _ ih =>
    have pre := ih (fun i k hik hkt ↦ cl i k hik (by omega)) (by omega)
    have last := A.one_step run t ht
    have cat := pre.join last (Set.disjoint_singleton_right.mpr (cl.end_fresh _))
    rw [show t+1-r = t-r+1 by omega]
    refine cat.enlarge ?_
    rintro c (⟨s,hs,hs',he⟩|hc)
    · exact ⟨s,hs,by omega,he⟩
    · exact ⟨t,by omega,by omega,(Set.mem_singleton_iff.mp hc).symm⟩

/-- If the two occurrences have opposite orientation we delete the
first link of the offending portion. It then closes at its other end. -/
lemma simple (safe : A.Safe a j) (run : S.Follows u x n) (hn : n ≤ 4*j) :
    A.Clean x (n+1) := by
  suffices aux : ∀ t ≤ n, A.Clean x (t+1) from aux _ le_rfl
  intro t ht
  induction t with
  | zero =>
    intro i k hik hkt
    omega
  | succ t ih =>
    have prev := ih (by omega)
    intro i k hik hkt eq
    by_cases small : k < t+1
    · exact prev i k hik small eq
    have ee : k = t+1 := by omega
    subst k
    rcases A.equal_keys eq with e | e
    · have p := segment run prev hik.le ht
      rw [e] at p
      exact safe.open_end p (by omega) (by omega) (by omega)
    · have ne : i+1 ≠ t+1 := by
        intro h
        apply A.turn_ne u (x i)
        rw [run i (by omega), h, e]
      have p := (A.forward_turn run i (by omega)).join
        (segment run prev (show i+1 ≤ t+1 by omega) ht) (empty_disjoint _)
      rw [e] at p
      exact safe.open_end p (by omega) (by omega) (by omega)

end Links
end VTHam.Orbit
