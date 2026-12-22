import VTHam.Records.Read

/-!
Possible reports from reading at most n steps with bounds on the
number of jumps and on the sum of the prices. Only the last vertex
and the set of inputs need to be retained.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Records.Network.Direction
open Routing

variable {V W : Type*} {N : Network V W} (D : N.Direction) (R : V → V → Prop)
    (Z : Set V)

def reports (x : V) (n j b : ℕ) : Set (V × Set W) :=
  {p | p.2 ⊆ N.internal Z ∧ ∃ t k a, D.Read R x p.1 t k a p.2 ∧ t ≤ n ∧ k ≤ j ∧ a ≤ b}

def plainReports (x : V) (n j b : ℕ) :=
  collect (fun y ↦ D.reports R Z y n j b) (N.fixed.neighborSet x)

def jumpReports (x : V) (n j b : ℕ) :=
  if j = 0 then ∅ else collect (fun y ↦ D.reports R Z y n (j-1) b) {y | R x y}

def add (i : W) (p : V × Set W) := (p.1,insert i p.2)

def markedReports (x : V) (n j b p : ℕ) (I : Set W) :=
  if b < p then ∅ else collect
    (fun i ↦ add i '' D.reports R Z (N.other i x) n j (b-p)) I

lemma nil_only (x : V) (j b : ℕ) : D.reports R Z x 0 j b ⊆ {(x,∅)} := by
  rintro ⟨y,U⟩ ⟨_,t,k,a,h,ht,_,_⟩
  change D.Read R x y t k a U at h
  obtain rfl : t = 0 := by omega
  cases h
  exact Set.mem_singleton _

lemma steps (x : V) (n j b : ℕ) :
    D.reports R Z x (n+1) j b ⊆ {(x,∅)} ∪ D.plainReports R Z x n j b ∪
      D.jumpReports R Z x n j b ∪ D.markedReports R Z x n j b 24 (D.out Z x) ∪
        D.markedReports R Z x n j b 32 (N.inc x) := by
  rintro ⟨y,U⟩ ⟨sub,t,k,a,h,ht,hk,ha⟩
  change D.Read R x y t k a U at h
  change U ⊆ N.internal Z at sub
  cases h with
  | nil => exact .inl (.inl (.inl (.inl rfl)))
  | @free _ v _ t k a _ e h =>
    exact .inl (.inl (.inl (.inr ⟨v,e,sub,t,k,a,h,by omega,hk,ha⟩)))
  | @jump _ v _ t k a _ e h =>
    left; left; right
    rw [jumpReports,ite_eq_right (by omega : ¬j = 0)]
    exact ⟨v,e,sub,t,k,a,h,by omega,by omega,ha⟩
  | @mark _ v _ t k a U i e h =>
    have inside : i ∈ N.internal Z := sub (Set.mem_insert _ _)
    have old : U ⊆ N.internal Z := fun _ h ↦ sub (Set.mem_insert_of_mem _ h)
    have part : (y,U) ∈ D.reports R Z (N.other i x) n j (b-D.price i x) := by
      rw [e.next]
      exact ⟨old,t,k,a,h,by omega,hk,by omega⟩
    by_cases hx : D.tail i = x
    · left; right
      have he : D.price i x = 24 := by simp [price,hx]
      rw [he] at ha part
      rw [markedReports,ite_eq_right (by omega : ¬ b < 24)]
      exact ⟨i,⟨inside,hx⟩,(y,U),part,rfl⟩
    · right
      have he : D.price i x = 32 := by simp [price,hx]
      rw [he] at ha part
      rw [markedReports,ite_eq_right (by omega : ¬ b < 32)]
      exact ⟨i,e.left,(y,U),part,rfl⟩

end VTHam.Records.Network.Direction
