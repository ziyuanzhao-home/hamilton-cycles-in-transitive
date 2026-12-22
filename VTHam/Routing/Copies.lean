import VTHam.Routing.Hall
import Mathlib.Data.Fintype.EquivFin

/-!
A family with enough distinct choices remains suitable for Hall after
duplicating every request. The same estimate handles both copies of each
cut and the seven alternatives for a nonconsecutive attachment.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Routing

variable {I E V : Type*} {L : I → Set E} {k m : ℕ}

def Wide (L : I → Set E) (k : ℕ) : Prop :=
  ∀ s : Set I, k * s.ncard ≤ (collect L s).ncard

theorem wide_disjoint [Finite I] [Finite E]
    (hd : Pairwise (fun i j ↦ Disjoint (L i) (L j))) (sz : ∀ i, k ≤ (L i).ncard) :
    Wide L k := by
  intro s
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert i s hi hs ih =>
    have e : collect L (insert i s) = L i ∪ collect L s := by
      ext y
      simp [or_and_right, exists_or]
    have disj : Disjoint (L i) (collect L s) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨j, hj, h⟩
      exact Set.disjoint_left.mp (hd (show i ≠ j by rintro rfl; contradiction)) hy h
    rw [e, Set.ncard_insert_of_notMem hi, Set.ncard_union_eq disj, Nat.mul_add, Nat.mul_one,
      Nat.add_comm (k * s.ncard)]
    exact Nat.add_le_add (sz i) ih

theorem Wide.mono (h : Wide L k) (hm : m ≤ k) : Wide L m :=
  fun s ↦ (Nat.mul_le_mul_right s.ncard hm).trans (h s)

theorem Wide.map (h : Wide L k) {z : E → V} (hz : Function.Injective z) :
    Wide (fun i ↦ z '' L i) k := by
  intro s
  have e : collect (fun i ↦ z '' L i) s = z '' collect L s := by
    ext v
    constructor
    · rintro ⟨i, hi, x, hx, rfl⟩
      exact ⟨x, ⟨i, hi, hx⟩, rfl⟩
    · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
      exact ⟨i, hi, x, hx, rfl⟩
  rw [e, Set.ncard_image_of_injective _ hz]
  exact h s

theorem Wide.copies [Finite I] [Finite E] {a : ℕ}
    (h : Wide L k) (hm : a * m ≤ k) :
    Wide (fun q : I × Fin m ↦ L q.1) a := by
  intro s
  let t := Prod.fst '' s
  have sub : s ⊆ t ×ˢ (Set.univ : Set (Fin m)) :=
    fun x hx ↦ ⟨⟨x, hx, rfl⟩, Set.mem_univ _⟩
  have len : s.ncard ≤ m * t.ncard := by
    simpa [Set.ncard_prod, Nat.card_eq_fintype_card, Nat.mul_comm] using Set.ncard_le_ncard sub
  have lists : collect L t ⊆ collect (fun q : I × Fin m ↦ L q.1) s := by
    rintro y ⟨i, ⟨q, hq, rfl⟩, hy⟩
    exact ⟨q, hq, hy⟩
  calc
    a * s.ncard ≤ a * (m * t.ncard) := Nat.mul_le_mul_left a len
    _ = a * m * t.ncard := (Nat.mul_assoc _ _ _).symm
    _ ≤ k * t.ncard := Nat.mul_le_mul_right _ hm
    _ ≤ _ := (h t).trans (Set.ncard_le_ncard lists)

theorem wide_rows [Finite I] [Finite E] (f : I × Fin m → E) (hf : Function.Injective f) :
    Wide (fun i ↦ Set.range (fun j ↦ f (i,j))) m := by
  apply wide_disjoint
  · intro i i' hi
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨j', hj'⟩
    exact hi (congrArg Prod.fst (hf hj'.symm))
  · intro i
    have hn : Function.Injective (fun j : Fin m ↦ f (i,j)) := by
      intro j j' e
      exact congrArg Prod.snd (hf e)
    rw [Set.ncard_range_of_injective hn]
    simp [Nat.card_eq_fintype_card]

end VTHam.Routing
