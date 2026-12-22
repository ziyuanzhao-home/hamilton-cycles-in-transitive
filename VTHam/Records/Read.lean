import VTHam.Records.Orient

/-!
A forward step costs 24 units of exponent and a backward step costs
32. In a closed trace at least one of the two readings therefore costs
at most 28 times the number of labelled inputs.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Records.Network

variable {V W : Type*} {N : Network V W} {R : V → V → Prop}
  {x y z : V} {U S : Set W} {n m j k a b : ℕ} {i : W}

namespace Direction
variable (D : N.Direction)

def price (i : W) (x : V) : ℕ := if D.tail i = x then 24 else 32

lemma price_sum (e : N.Uses i x y) : D.price i x + D.price i y = 56 := by
  rcases D.tail_or e with h|h
  · simp [price,h,e.ne]
  · simp [price,h,e.ne.symm]

/-- For an upper bound we can count readings that repeat an input. -/
inductive Read (D : N.Direction) (R : V → V → Prop) :
    V → V → ℕ → ℕ → ℕ → Set W → Prop where
  | nil (x : V) : Read D R x x 0 0 0 ∅
  | mark {x y z : V} {n j a : ℕ} {U : Set W} (i : W) :
      N.Uses i x y → Read D R y z n j a U →
      Read D R x z (n+1) j (a+D.price i x) (insert i U)
  | free {x y z : V} {n j a : ℕ} {U : Set W} :
      N.fixed.Adj x y → Read D R y z n j a U → Read D R x z (n+1) j a U
  | jump {x y z : V} {n j a : ℕ} {U : Set W} :
      R x y → Read D R y z n j a U → Read D R x z (n+1) (j+1) a U

namespace Read
variable {D}

lemma append (h : D.Read R x y n j a U) (g : D.Read R y z m k b S) :
    D.Read R x z (n+m) (j+k) (a+b) (U ∪ S) := by
  induction h with
  | nil => simpa using g
  | mark i e _ ih =>
    rw [Nat.succ_add, Set.insert_union, Nat.add_right_comm _ (D.price _ _)]
    exact .mark i e (ih g)
  | free e _ ih => rw [Nat.succ_add]; exact .free e (ih g)
  | jump e _ ih => rw [Nat.succ_add,Nat.succ_add]; exact .jump e (ih g)

lemma edge (e : N.Uses i x y) : D.Read R x y 1 0 (D.price i x) {i} := by
  simpa using (mark (D := D) (R := R) i e (.nil _))

lemma plain (e : N.fixed.Adj x y) : D.Read R x y 1 0 0 ∅ := .free e (.nil _)

lemma leap (e : R x y) : D.Read R x y 1 1 0 ∅ := .jump e (.nil _)

end Read

theorem both [Finite W] (h : N.Trace R x y n j U)
    (sym : ∀ ⦃x y⦄, R x y → R y x) :
    ∃ a b, D.Read R x y n j a U ∧ D.Read R y x n j b U ∧ a+b = 56*U.ncard := by
  induction h with
  | nil => exact ⟨_,_,.nil _,.nil _,by simp⟩
  | @mark x y z n j U i e hi _ ih =>
    obtain ⟨a,b,p,q,eq⟩ := ih
    refine ⟨a + D.price i x, b + D.price i y, .mark _ e p, ?_, ?_⟩
    · simpa only [Set.union_singleton, Nat.add_zero] using q.append (Read.edge e.symm)
    · rw [Set.ncard_insert_of_notMem hi]
      have := D.price_sum e
      omega
  | free e _ ih =>
    obtain ⟨a,b,p,q,eq⟩ := ih
    exact ⟨a,b,.free e p,by simpa using q.append (Read.plain e.symm),eq⟩
  | jump e _ ih =>
    obtain ⟨a,b,p,q,eq⟩ := ih
    exact ⟨a,b,.jump e p,by simpa using q.append (Read.leap (sym e)),eq⟩

lemma cheap [Finite W] (h : N.Trace R x x n j U)
    (sym : ∀ ⦃x y⦄, R x y → R y x) :
    ∃ a ≤ 28*U.ncard, D.Read R x x n j a U := by
  obtain ⟨a,b,p,q,eq⟩ := D.both h sym
  by_cases ha : a ≤ 28*U.ncard
  · exact ⟨a,ha,p⟩
  · exact ⟨b,by omega,q⟩

end Direction
end VTHam.Records.Network
