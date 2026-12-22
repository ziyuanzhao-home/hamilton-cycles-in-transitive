import VTHam.Columns.Tracks
import VTHam.Columns.Junction

/-!
# Port ranks and the exact set of interfaces

There are ℓ² + 1 runs. A left port of the ith run has rank N+i,
a right port has rank N-1-i. Every interior insertion joins a
right port to a left port of the next run. Only the left ports
of the first run can be paired by the returns.
-/

noncomputable section

namespace VTHam.Join.Coordinates

open Set Columns Columns.Tracks Widths
open scoped Classical

variable {V : Type*} {ℓ : ℕ} (p : Placement ℓ V) (s : Bool)

abbrev count (ℓ : ℕ) := ℓ^2+1
abbrev port := ↥(boundary p s)

def rank (x : V) : ℕ :=
  if h : ∃ a, x ∈ sector p s a 0 then railRank (count ℓ) h.choose.val false
  else if h : ∃ a, x ∈ sector p s a (ℓ-1) then railRank (count ℓ) h.choose.val true
  else 0

lemma at_left (hℓ : 2 ≤ ℓ) {a : Run ℓ} {x : V} (h : x ∈ sector p s a 0) :
    rank p s x = railRank (count ℓ) a.val false := by
  have e : ∃ a, x ∈ sector p s a 0 := ⟨a,h⟩
  have eq := (separated p s (by omega) (Nat.zero_le _) (Nat.zero_le _) e.choose_spec h).1
  rw [rank,dite_eq_left e,eq]

lemma at_right (hℓ : 2 ≤ ℓ) {a : Run ℓ} {x : V} (h : x ∈ sector p s a (ℓ-1)) :
    rank p s x = railRank (count ℓ) a.val true := by
  have hn : ¬ ∃ b, x ∈ sector p s b 0 := by
    rintro ⟨b,f⟩
    have := (separated p s (by omega) le_rfl (Nat.zero_le _) h f).2
    omega
  have e : ∃ a, x ∈ sector p s a (ℓ-1) := ⟨a,h⟩
  have eq := (separated p s (by omega) le_rfl le_rfl e.choose_spec h).1
  rw [rank,dite_eq_right hn,dite_eq_left e,eq]

def order (hℓ : 2 ≤ ℓ) : OrderData (port p s) where
  rank x := rank p s x.val
  cap := 2 * count ℓ
  bound x := by
    obtain ⟨a,h|h⟩ := x.property
    · rw [at_left p s hℓ h]
      have h₁ : a.val < count ℓ := a.isLt
      simp [railRank]
      omega
    · rw [at_right p s hℓ h]
      have h₁ : a.val < count ℓ := a.isLt
      change count ℓ - 1 - a.val < 2 * count ℓ
      omega

lemma values : Set.range (Subtype.val : port p s → V) = boundary p s := by
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

lemma sum (hℓ : 2 ≤ ℓ) (a : Run ℓ) (i j : port p s)
    (hi : i.val ∈ sector p s a 0) (hj : j.val ∈ sector p s a (ℓ-1)) :
    (order p s hℓ).rank i + (order p s hℓ).rank j + 1 = (order p s hℓ).cap := by
  change rank p s i.val + rank p s j.val + 1 = 2 * count ℓ
  rw [at_left p s hℓ hi,at_right p s hℓ hj]
  exact railRanks a.isLt

def first := sector p s 0 0
def between (i : Fin (ℓ^2)) := sector p s i.castSucc (ℓ-1) ∪ sector p s i.succ 0
def final := sector p s (Fin.last (ℓ^2)) (ℓ-1)

lemma first_eq : first p s = p.zone (column s 0) := sector_eq p s _ (by simp)

lemma between_eq (hℓ : 0 < ℓ) (i : Fin (ℓ^2)) :
    between p s i = p.zone (column s (insertion hℓ i).castSucc) ∪
      p.zone (column s (insertion hℓ i).succ) := by
  unfold between
  congr 1
  · apply sector_eq
    have := insertion_right hℓ i
    rw [Fin.val_succ,Nat.mul_succ] at this
    rw [Fin.val_castSucc,Fin.val_castSucc]
    omega
  · apply sector_eq
    rw [insertion_right,Fin.val_succ,add_zero]

def lastIndex (hℓ : 0 < ℓ) : Fin (steps ℓ) :=
  ⟨steps ℓ - 1, Nat.sub_lt (Nat.mul_pos hℓ (Nat.succ_pos _)) Nat.one_pos⟩

lemma lastIndex_succ (hℓ : 0 < ℓ) :
    (lastIndex hℓ).succ = Fin.last (steps ℓ) := by
  have pos : 0 < steps ℓ := Nat.mul_pos hℓ (Nat.succ_pos _)
  apply Fin.ext
  simp only [Fin.val_succ,lastIndex,Fin.val_last]
  omega

lemma final_eq (hℓ : 0 < ℓ) :
    final p s = p.zone (column s (lastIndex hℓ).castSucc) := by
  apply sector_eq
  simp only [lastIndex,Fin.val_castSucc,steps,Nat.mul_succ,Fin.val_last]
  omega

lemma covers : first p s ∪ (⋃ i, between p s i) ∪ final p s = boundary p s := by
  ext x
  constructor
  · rintro ((hx|hx)|hx)
    · exact ⟨0,.inl hx⟩
    · obtain ⟨i,h|h⟩ := Set.mem_iUnion.mp hx
      · exact ⟨i.castSucc,.inr h⟩
      · exact ⟨i.succ,.inl h⟩
    · exact ⟨_,.inr hx⟩
  · rintro ⟨a,h|h⟩
    · cases a using Fin.cases with
      | zero => exact .inl (.inl h)
      | succ i => exact .inl (.inr (Set.mem_iUnion.mpr ⟨i,.inr h⟩))
    · cases a using Fin.lastCases with
      | last => exact .inr h
      | cast i => exact .inl (.inr (Set.mem_iUnion.mpr ⟨i,.inl h⟩))

lemma high (hℓ : 2 ≤ ℓ) (x : V) (h : x ∈ first p s) :
    2 * count ℓ ≤ rank p s x + rank p s x := by
  have he := at_left p s hℓ (a := 0) (x := x) h
  simp [he,railRank,two_mul]

lemma common {B : Set V} (inside : boundary p s ⊆ B)
    (extra : ∀ x ∈ B, x ∉ boundary p s → ∀ i : Fin (steps ℓ),
      x ∉ p.zone (column s i.castSucc)) (hℓ : 0 < ℓ) :
    area p s ∩ B = Set.range (Subtype.val : port p s → V) := by
  rw [values]
  refine Set.Subset.antisymm ?_ (fun _ h => ⟨boundary_area p s h,inside h⟩)
  rintro x ⟨hx,hb⟩
  obtain ⟨i,hi⟩ := (mem_area p s hℓ).mp hx
  by_contra no
  exact extra x hb no i hi

end VTHam.Join.Coordinates
