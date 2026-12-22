import VTHam.Exits.Conflict
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring

/-!
# One gate per second-table component

An option designates a B pair. Several options can belong to the same
gate, even if they are offered on different lists. Two different options
conflict when their gates agree or visit the same A path.
-/

noncomputable section

namespace VTHam.Join

open Chvatal.Conflict
open scoped Classical

private lemma bound_union {P Q : Type*} [Finite P] [Finite Q]
    {S : Set P} {T : Set Q} (F : P → Set Q) {n m : ℕ}
    (hs : S.ncard ≤ n) (hf : ∀ x, (F x).ncard ≤ m)
    (hc : ∀ y ∈ T, ∃ x ∈ S, y ∈ F x) : T.ncard ≤ n * m := by
  let U := S.toFinite.toFinset
  have hu : U.card ≤ n := by rwa [Set.ncard_eq_toFinset_card S] at hs
  have hsub : T ⊆ ⋃ x ∈ U, F x := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hc y hy
    exact Set.mem_iUnion₂.mpr ⟨x,(Set.Finite.mem_toFinset _).mpr hx,hxy⟩
  calc
    _ ≤ (⋃ x ∈ U, F x).ncard := Set.ncard_le_ncard hsub
    _ ≤ ∑ x ∈ U, (F x).ncard := U.set_ncard_biUnion_le F
    _ ≤ ∑ _ ∈ U, m := Finset.sum_le_sum fun x _ => hf x
    _ = U.card * m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * m := Nat.mul_le_mul_right m hu

variable {I E K P : Type*}

def gateConflicts (gate : E → K) (visit : K → P → Prop) : Conflicts E where
  rel e f := e ≠ f ∧ (gate e = gate f ∨ ∃ p, visit (gate e) p ∧ visit (gate f) p)
  symm := by
    rintro e f ⟨hne,h | ⟨p,he,hf⟩⟩
    · exact ⟨hne.symm,.inl h.symm⟩
    · exact ⟨hne.symm,.inr ⟨p,hf,he⟩⟩
  irrefl := fun _ h => h.1 rfl

variable [Finite E] [Finite K] [Finite P]

lemma gate_bound (gate : E → K) (visit : K → P → Prop) {q k : ℕ}
    (options : ∀ a, {e | gate e = a}.ncard ≤ q)
    (paths : ∀ a, {p | visit a p}.ncard ≤ q)
    (gates : ∀ p, {a | visit a p}.ncard ≤ k) :
    Exits.ClosedBound (gateConflicts gate visit) ((1 + q * k) * q) := by
  intro e
  let R : Set K := {a | ∃ p, visit (gate e) p ∧ visit a p}
  have hr : R.ncard ≤ q * k :=
    bound_union (fun p => {a | visit a p}) (paths (gate e)) gates fun _ h => h
  let S : Set K := {gate e} ∪ R
  have hs : S.ncard ≤ 1 + q * k := by
    refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_singleton]
    exact Nat.add_le_add_left hr 1
  refine bound_union (fun a => {f | gate f = a}) hs options ?_
  rintro f (he | ⟨_,h | ⟨p,hf,he⟩⟩)
  · exact ⟨gate e, Or.inl rfl, congrArg gate he⟩
  · exact ⟨gate e, Or.inl rfl, h⟩
  · exact ⟨gate f, Or.inr ⟨p,he,hf⟩, rfl⟩

lemma gate_budget {q k : ℕ} (h : 2 * q^2 + 2 < k) :
    2 * ((1 + q * k) * q) < k^2 := by
  have hq : q ≤ q^2 := by rw [sq]; exact Nat.le_mul_self _
  have hqk : q ≤ k := by omega
  calc
    _ = 2*q + 2*q^2*k := by ring
    _ ≤ 2*k + 2*q^2*k := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hqk) _
    _ = (2*q^2+2)*k := by ring
    _ < k*k := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = k^2 := (sq k).symm

/-- The sets of paths touched by the chosen gates are pairwise disjoint.
In particular each path can lose an A-pair in at most one chosen gate. -/
theorem choose_gates [Finite I] (owner : E → I) (gate : E → K) (visit : K → P → Prop)
    {q k : ℕ} (hk : 2 * q^2 + 2 < k)
    (large : ∀ i, k^2 ≤ {e | owner e = i}.ncard)
    (options : ∀ a, {e | gate e = a}.ncard ≤ q)
    (paths : ∀ a, {p | visit a p}.ncard ≤ q)
    (gates : ∀ p, {a | visit a p}.ncard ≤ k) :
    ∃ f : I → E, (∀ i, owner (f i) = i) ∧ Function.Injective (gate ∘ f) ∧
      ∀ i j p, visit (gate (f i)) p → visit (gate (f j)) p → i = j := by
  obtain ⟨f,hf,hc⟩ := Exits.conflict_choice owner (gateConflicts gate visit)
    (gate_bound gate visit options paths gates)
    (fun i => (gate_budget hk).trans_le (large i))
  have hinj : Function.Injective f := Function.LeftInverse.injective hf
  refine ⟨f,hf,?_,?_⟩
  · intro i j he
    by_contra hn
    exact hc i j ⟨hinj.ne hn,Or.inl he⟩
  · intro i j p hi hj
    by_contra hn
    exact hc i j ⟨hinj.ne hn,Or.inr ⟨p,hi,hj⟩⟩

end VTHam.Join
