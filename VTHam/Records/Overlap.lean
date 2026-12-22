import VTHam.Records.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Counting with the layer attached to each edge. Vertices in a given
set may contribute to two layers. Labels in different layers are kept
distinct even if their endpoints agree.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Records

variable {K V : Type} [Fintype K] [Fintype V] {W : K → Type} [∀ j, Fintype (W j)]

lemma ncard_as_sum (U : Set V) :
    U.ncard = ∑ v, if v ∈ U then (1 : ℕ) else 0 := by
  rw [Set.ncard_eq_toFinset_card', ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext v
  simp

lemma ncard_layers (U : Set (Σ j, W j)) :
    U.ncard = ∑ j, {i : W j | (⟨j,i⟩ : Σ j, W j) ∈ U}.ncard := by
  rw [ncard_as_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [ncard_as_sum]
  rfl

def Multiplicity (A : K → Set V) (s : ℕ) :=
  ∀ v : V, {j | v ∈ A j}.ncard ≤ s

lemma Multiplicity.total {A : K → Set V} {s : ℕ} (h : Multiplicity A s) (Z : Set V) :
    ∑ j, (Z ∩ A j).ncard ≤ s * Z.ncard := by
  simp only [ncard_as_sum,mem_inter_iff]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro v _
  by_cases hv : v ∈ Z
  · simpa only [hv, true_and, if_true, mul_one, ncard_as_sum, mem_setOf_eq] using h v
  · simp [hv]

namespace Network
variable {N : Network V (Σ j, W j)} {A : K → Set V} {s b m : ℕ}

theorem union_degree (twice : Multiplicity A s)
    (source : ∀ j (i : W j), N.src ⟨j,i⟩ ∈ A j)
    (dest : ∀ j (i : W j), N.dst ⟨j,i⟩ ∈ A j)
    (degree : ∀ j x, {i : W j | (⟨j,i⟩ : Σ j, W j) ∈ N.inc x}.ncard ≤ b)
    (x : V) : (N.inc x).ncard ≤ b*s := by
  rw [ncard_layers]
  apply le_trans _ (Nat.mul_le_mul_left b (twice x))
  rw [ncard_as_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases hx : x ∈ A j
  · simpa only [mem_setOf_eq,hx,if_true,mul_one] using degree j x
  · have e : {i : W j | (⟨j,i⟩ : Σ j, W j) ∈ N.inc x} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      rcases hi with a|a
      · exact hx (a.symm ▸ source j i)
      · exact hx (a.symm ▸ dest j i)
    rw [e, Set.ncard_empty]
    exact Nat.zero_le _

theorem union_sparse (twice : Multiplicity A s)
    (sparse : ∀ j (Z : Set V), Z.ncard ≤ m →
      {i : W j | (⟨j,i⟩ : Σ j, W j) ∈ N.internal Z}.ncard ≤ b*(Z ∩ A j).ncard)
    (Z : Set V) (small : Z.ncard ≤ m) :
    (N.internal Z).ncard ≤ b*s*Z.ncard := by
  rw [ncard_layers, Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ (twice.total Z))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ sparse j Z small

end Network
end VTHam.Records
