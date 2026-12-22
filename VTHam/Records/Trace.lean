import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset

/-!
A trace records its two endpoints, total length, number of jumps and
the set of labelled inputs actually used. Ordinary edges may recur.
No labelled input can be used twice, in either direction.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Records

variable {V W : Type*}

structure Network (V W : Type*) where
  src : W → V
  dst : W → V
  ne : ∀ i, src i ≠ dst i
  fixed : SimpleGraph V

namespace Network
variable (N : Network V W)

def Uses (i : W) (x y : V) : Prop :=
  (x = N.src i ∧ y = N.dst i) ∨ (x = N.dst i ∧ y = N.src i)

def inc (x : V) : Set W := {i | x = N.src i ∨ x = N.dst i}

def internal (U : Set V) : Set W := {i | N.src i ∈ U ∧ N.dst i ∈ U}

def other (i : W) (x : V) : V := if x = N.src i then N.dst i else N.src i

variable {N} {i : W} {x y z : V}

lemma Uses.left (e : N.Uses i x y) : i ∈ N.inc x :=
  e.imp And.left And.left

lemma Uses.symm (e : N.Uses i x y) : N.Uses i y x :=
  e.elim (fun h ↦ .inr h.symm) (fun h ↦ .inl h.symm)

lemma Uses.ne (e : N.Uses i x y) : x ≠ y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact N.ne _
  · exact (N.ne _).symm

lemma Uses.next (e : N.Uses i x y) : N.other i x = y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [other]
  · simp [other,(N.ne i).symm]

inductive Trace (N : Network V W) (R : V → V → Prop) :
    V → V → ℕ → ℕ → Set W → Prop where
  | nil (x : V) : Trace N R x x 0 0 ∅
  | mark {x y z : V} {n j : ℕ} {U : Set W} (i : W) : N.Uses i x y → i ∉ U → Trace N R y z n j U →
      Trace N R x z (n+1) j (insert i U)
  | free {x y z : V} {n j : ℕ} {U : Set W} : N.fixed.Adj x y → Trace N R y z n j U →
      Trace N R x z (n+1) j U
  | jump {x y z : V} {n j : ℕ} {U : Set W} : R x y → Trace N R y z n j U →
      Trace N R x z (n+1) (j+1) U

namespace Trace

variable {R R' : V → V → Prop} {U S : Set W} {n m j k : ℕ}

lemma edge (e : N.Uses i x y) : N.Trace R x y 1 0 {i} :=
  by simpa using (mark (R := R) i e (by simp) (.nil _))

lemma plain (e : N.fixed.Adj x y) : N.Trace R x y 1 0 ∅ :=
  .free e (.nil _)

lemma leap (e : R x y) : N.Trace R x y 1 1 ∅ :=
  .jump e (.nil _)

lemma append (a : N.Trace R x y n j U) (b : N.Trace R y z m k S)
    (d : Disjoint U S) : N.Trace R x z (n+m) (j+k) (U ∪ S) := by
  induction a with
  | nil => simpa using b
  | @mark x v y n j U i e hi _ ih =>
    rw [Nat.succ_add, Set.insert_union]
    have hd := Set.disjoint_insert_left.mp d
    exact .mark i e (fun h ↦ h.elim hi hd.1) (ih b hd.2)
  | free e _ ih => rw [Nat.succ_add]; exact .free e (ih b d)
  | jump e _ ih => rw [Nat.succ_add, Nat.succ_add]; exact .jump e (ih b d)

lemma reverse (a : N.Trace R x y n j U) (sym : ∀ ⦃x y⦄, R x y → R y x) :
    N.Trace R y x n j U := by
  induction a with
  | nil => exact .nil _
  | mark i e hi _ ih =>
    simpa only [Set.union_singleton, Nat.add_zero] using
      ih.append (edge e.symm) (Set.disjoint_singleton_right.mpr hi)
  | free e _ ih => simpa using ih.append (plain e.symm) (Set.disjoint_empty _)
  | jump e _ ih => simpa using ih.append (leap (sym e)) (Set.disjoint_empty _)

lemma change_relation (a : N.Trace R x y n j U) (h : j = 0) :
    N.Trace R' x y n j U := by
  induction a with
  | nil => exact .nil _
  | mark i e hi _ ih => exact .mark i e hi (ih h)
  | free e _ ih => exact .free e (ih h)
  | jump => contradiction

lemma length (a : N.Trace R x y n j U) [Finite W] : U.ncard + j ≤ n := by
  induction a with
  | nil => simp
  | mark i e hi _ ih => rw [Set.ncard_insert_of_notMem hi]; omega
  | free e _ ih => omega
  | jump e _ ih => omega

lemma sub (a : N.Trace R x y n j U) {N' : Network V W}
    (same : ∀ i ∈ U, ∀ x y, N.Uses i x y → N'.Uses i x y) (fixed : N.fixed ≤ N'.fixed) :
    N'.Trace R x y n j U := by
  induction a with
  | nil => exact .nil _
  | mark i e hi _ ih =>
    exact .mark i (same i (Set.mem_insert _ _) _ _ e) hi
      (ih (fun _ h ↦ same _ (Set.mem_insert_of_mem _ h)))
  | free e _ ih => exact .free (fixed e) (ih same)
  | jump e _ ih => exact .jump e (ih same)

end Trace
end Network
end VTHam.Records
