import VTHam.Records.Trace

/-!
Reroot a closed trace at either end of any specified input. This also
gives the common small set on which the orientation can be chosen.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Records.Network

variable {V W : Type*} {N : Network V W} {R : V → V → Prop}
  {x y z : V} {U : Set W} {n j : ℕ} {i : W}

namespace Trace

def Through (N : Network V W) (R : V → V → Prop) (x y z : V)
    (n j : ℕ) (U : Set W) : Prop :=
  ∃ a b c d A B, N.Trace R x z a c A ∧ N.Trace R z y b d B ∧
    Disjoint A B ∧ A ∪ B = U ∧ a+b = n ∧ c+d = j

lemma through (h : N.Trace R x y n j U) (hi : i ∈ U) (hz : i ∈ N.inc z) :
    Through N R x y z n j U := by
  induction h with
  | nil => contradiction
  | @mark x p y n j S w e hw t ih =>
    rcases hi with rfl | hi
    · have endp : z = x ∨ z = p := by
        rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hz
        · exact Or.symm hz
      rcases endp with rfl|rfl
      · exact ⟨_,_,_,_,_,_,.nil _,.mark _ e hw t,Set.empty_disjoint _,by simp,by omega,by omega⟩
      · exact ⟨_,_,_,_,_,_,edge e,t,Set.disjoint_singleton_left.mpr hw,by simp,by omega,by omega⟩
    · obtain ⟨a,b,c,d,A,B,l,r,dis,eq,h₁,h₂⟩ := ih hi
      have notin : w ∉ A ∪ B := eq.symm ▸ hw
      have ha : w ∉ A := fun h ↦ notin (.inl h)
      have hb : w ∉ B := fun h ↦ notin (.inr h)
      exact ⟨_,_,_,_,_,_,.mark _ e ha l,r,Set.disjoint_insert_left.mpr ⟨hb,dis⟩,
        by rw [Set.insert_union,eq],by omega,h₂⟩
  | free e _ ih =>
    obtain ⟨a,b,c,d,A,B,l,r,dis,eq,h₁,h₂⟩ := ih hi
    exact ⟨_,_,_,_,_,_,.free e l,r,dis,eq,by omega,h₂⟩
  | jump e _ ih =>
    obtain ⟨a,b,c,d,A,B,l,r,dis,eq,h₁,h₂⟩ := ih hi
    exact ⟨_,_,_,_,_,_,.jump e l,r,dis,eq,by omega,by omega⟩

lemma rotate (h : N.Trace R x x n j U) (hi : i ∈ U) : N.Trace R (N.src i) (N.src i) n j U := by
  obtain ⟨a,b,c,d,A,B,l,r,dis,eq,h₁,h₂⟩ := h.through hi (z := N.src i) (.inl rfl)
  have rot := r.append l dis.symm
  rw [Nat.add_comm b a,Nat.add_comm d c,Set.union_comm B A,eq,h₁,h₂] at rot
  exact rot

end Trace

def ball (N : Network V W) (R : V → V → Prop) (x : V) (n : ℕ) : Set V :=
  {z | ∃ a j U, N.Trace R x z a j U ∧ a ≤ n ∧ j ≤ 1}

lemma Trace.inside {k} (h : N.Trace R x y n j U) (hn : n ≤ k) (hj : j ≤ 1) :
    U ⊆ N.internal (N.ball R x k) := by
  intro i hi
  have part (z) (hz : i ∈ N.inc z) : z ∈ N.ball R x k := by
    obtain ⟨a,b,c,d,A,B,l,_,_,_,h₁,h₂⟩ := h.through hi hz
    exact ⟨_,_,_,l,by omega,by omega⟩
  exact ⟨part _ (.inl rfl),part _ (.inr rfl)⟩

end VTHam.Records.Network
