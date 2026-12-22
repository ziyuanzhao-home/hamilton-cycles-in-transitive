import VTHam.Widths.Placement

/-!
Straight runs occupy all columns before the last one. Their boundaries
are determined by the multiples of the spacing, before any matching
or pairing has been made.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Columns.Tracks
open Widths

variable {ℓ : ℕ} {V : Type*} (p : Placement ℓ V) (s : Bool)

abbrev Run (ℓ : ℕ) := Fin (ℓ^2+1)
abbrev Index (ℓ : ℕ) := Fin (steps ℓ+1)

def sector (a : Run ℓ) (i : ℕ) : Set V :=
  {x | ∃ j : Index ℓ, j.val = ℓ*a.val+i ∧ x ∈ p.zone (column s j)}

def area : Set V := {x | ∃ a i, i ≤ ℓ-1 ∧ x ∈ sector p s a i}
def boundary : Set V := {x | ∃ a, x ∈ sector p s a 0 ∨ x ∈ sector p s a (ℓ-1)}

lemma sector_eq {a : Run ℓ} {i : ℕ} (j : Index ℓ) (h : j.val = ℓ*a.val+i) :
    sector p s a i = p.zone (column s j) := by
  ext x
  constructor
  · rintro ⟨k,e,hx⟩
    rwa [show k = j from Fin.ext (e.trans h.symm)] at hx
  · exact fun hx ↦ ⟨j,h,hx⟩

lemma unique {j k : Index ℓ} {x : V}
    (hx : x ∈ p.zone (column s j)) (hy : x ∈ p.zone (column s k)) : j = k :=
  (Block.column.inj ((Block.mem_cells.mp hx.2).symm.trans (Block.mem_cells.mp hy.2))).2

lemma separated (hℓ : 0 < ℓ) {a b : Run ℓ} {i j : ℕ} {x : V}
    (hi : i ≤ ℓ-1) (hj : j ≤ ℓ-1) (hx : x ∈ sector p s a i) (hy : x ∈ sector p s b j) :
    a = b ∧ i = j := by
  obtain ⟨u,e,h⟩ := hx
  obtain ⟨v,f,g⟩ := hy
  obtain rfl := unique p s h g
  have eq : ℓ*a.val+i = ℓ*b.val+j := e.symm.trans f
  have far {c d : ℕ} (hlt : c < d) : ℓ*c+ℓ ≤ ℓ*d := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left ℓ hlt
  have he : a.val = b.val := by
    rcases lt_trichotomy a.val b.val with lt|eq'|gt
    · have := far lt
      omega
    · exact eq'
    · have := far gt
      omega
  exact ⟨Fin.ext he,by rw [he] at eq; omega⟩

lemma before {a : Run ℓ} {i : ℕ} (h : i < ℓ) : ℓ*a.val+i < steps ℓ := by
  have le := Nat.mul_le_mul_left ℓ (show a.val+1 ≤ ℓ^2+1 from a.isLt)
  rw [Nat.mul_succ ℓ a.val] at le
  unfold steps
  omega

def index (a : Run ℓ) (i : ℕ) (hi : i < ℓ-1) : Fin (steps ℓ) :=
  ⟨ℓ*a.val+i,before (a := a) (i := i) (by omega)⟩

lemma left (a : Run ℓ) (i : ℕ) (hi : i < ℓ-1) :
    sector p s a i = p.zone (column s (index a i hi).castSucc) :=
  sector_eq p s _ rfl

lemma right (a : Run ℓ) (i : ℕ) (hi : i < ℓ-1) :
    sector p s a (i+1) = p.zone (column s (index a i hi).succ) :=
  sector_eq p s _ (Nat.add_assoc _ _ _)

lemma mem_area (hℓ : 0 < ℓ) {x} :
    x ∈ area p s ↔ ∃ j : Fin (steps ℓ), x ∈ p.zone (column s j.castSucc) := by
  constructor
  · rintro ⟨a,i,hi,j,e,h⟩
    have lt := before (a := a) (i := i) (by omega)
    exact ⟨⟨j.val,by omega⟩,h⟩
  · rintro ⟨j,h⟩
    have sm := Nat.mod_lt j.val hℓ
    have lt : j.val / ℓ < ℓ^2+1 :=
      (Nat.div_lt_iff_lt_mul hℓ).mpr (by rw [Nat.mul_comm]; exact j.isLt)
    refine ⟨⟨j.val/ℓ,lt⟩,j.val%ℓ,by omega,j.castSucc,?_,h⟩
    exact (Nat.div_add_mod j.val ℓ).symm

lemma boundary_area : boundary p s ⊆ area p s := by
  rintro x ⟨a,h|h⟩
  · exact ⟨a,0,Nat.zero_le _,h⟩
  · exact ⟨a,ℓ-1,le_rfl,h⟩

end VTHam.Columns.Tracks
