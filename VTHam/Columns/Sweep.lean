import VTHam.Columns.Grid
import VTHam.Records.Trace

/-!
A row is indexed by its initial vertex. The map to a later column
is the composite of the successive perfect matchings.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns
open Records

variable {I V W : Type*} {d : ℕ}

structure Sweep (I V : Type*) (d : ℕ) where
  col : I → ℕ → Set V
  separated : ∀ {a b i j x}, i ≤ d → j ≤ d →
    x ∈ col a i → x ∈ col b j → a = b ∧ i = j
  next : ∀ a i, i < d → ↥(col a i) ≃ ↥(col a (i+1))
  size : 2 ≤ d

namespace Sweep
variable (S : Sweep I V d)

abbrev Row := Σ a, ↥(S.col a 0)

def travel (a : I) : ∀ i, i ≤ d → ↥(S.col a 0) ≃ ↥(S.col a i)
  | 0, _ => Equiv.refl _
  | i+1, h => (travel a i (Nat.le_of_succ_le h)).trans (S.next a i h)

def pos (r : S.Row) (i : ℕ) : V :=
  if h : i ≤ d then (S.travel r.1 i h r.2).val else r.2.val

lemma pos_eq (r : S.Row) {i} (h : i ≤ d) :
    S.pos r i = (S.travel r.1 i h r.2).val := by rw [pos, dite_eq_left h]

lemma mem (r : S.Row) {i} (h : i ≤ d) : S.pos r i ∈ S.col r.1 i :=
  (S.pos_eq r h).symm ▸ (S.travel r.1 i h r.2).property

lemma cover {a i x} (hi : i ≤ d) (hx : x ∈ S.col a i) :
    ∃ r : S.Row, r.1 = a ∧ x = S.pos r i := by
  obtain ⟨u,hu⟩ := (S.travel a i hi).surjective ⟨x,hx⟩
  refine ⟨⟨a,u⟩,rfl,?_⟩
  rw [S.pos_eq _ hi]
  exact congrArg Subtype.val hu.symm

def grid : Grid S.Row V d where
  size := S.size
  pos := S.pos
  unique := by
    rintro ⟨a,r⟩ ⟨b,s⟩ i j hi hj he
    have hx := S.mem ⟨a,r⟩ hi
    rw [he] at hx
    have eq : a = b ∧ i = j := S.separated hi hj hx (S.mem ⟨b,s⟩ hj)
    obtain ⟨rfl,rfl⟩ := eq
    rw [S.pos_eq _ hi,S.pos_eq _ hi] at he
    have : r = s := (S.travel a i hi).injective (Subtype.ext he)
    rw [this]
    exact ⟨rfl,rfl⟩

def area : Set V := {x | ∃ a i, i ≤ d ∧ x ∈ S.col a i}
def boundary : Set V := {x | ∃ a, x ∈ S.col a 0 ∨ x ∈ S.col a d}

lemma grid_area : S.grid.area = S.area := by
  ext x
  constructor
  · rintro ⟨r,i,hi,rfl⟩
    exact ⟨r.1,i,hi,S.mem _ hi⟩
  · rintro ⟨a,i,hi,hx⟩
    obtain ⟨r,_,e⟩ := S.cover hi hx
    exact ⟨r,i,hi,e⟩

lemma grid_boundary : S.grid.tips = S.boundary := by
  ext x
  constructor
  · rintro ⟨r,h|h⟩
    · rw [h]
      exact ⟨r.1,.inl (S.mem _ (Nat.zero_le _))⟩
    · rw [h]
      exact ⟨r.1,.inr (S.mem _ le_rfl)⟩
  · rintro ⟨a,h|h⟩
    · obtain ⟨r,_,e⟩ := S.cover (Nat.zero_le _) h
      exact ⟨r,.inl e⟩
    · obtain ⟨r,_,e⟩ := S.cover le_rfl h
      exact ⟨r,.inr e⟩

def Follows (E : V → V → Prop) : Prop :=
  ∀ a i (hi : i < d) (x : ↥(S.col a i)), E x.val (S.next a i hi x).val

lemma follows {E : V → V → Prop} (h : S.Follows E) (r : S.Row) {i} (hi : i < d) :
    E (S.grid.pos r i) (S.grid.pos r (i+1)) := by
  change E (S.pos r i) (S.pos r (i+1))
  rw [S.pos_eq _ hi.le,S.pos_eq _ hi]
  exact h r.1 i hi (S.travel r.1 i hi.le r.2)

lemma sub {G : SimpleGraph V} (h : S.Follows G.Adj) : S.grid.line ≤ G := by
  rintro _ _ ⟨r,i,j,hi,hj,e,rfl,rfl⟩
  rcases e with rfl|rfl
  · exact S.follows h r hj
  · exact (S.follows h r hi).symm

end Sweep
end VTHam.Columns
