import VTHam.Join.Panels

/-!
# Selecting and combining the fixed stages

A is a lower bound on the actual graph. J₀ bounds the compressed graph. It can record, for example,
all the B extensions and the prescribed edges. H is the permitted
graph. Passing both bounds through the construction allows the
prescription to remain induced after all stages have been combined.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns
open scoped Classical

variable {V J : Type*} {r : V → ℕ} {c : ℕ}
    {R A H G Q K J₀ : SimpleGraph V} {B T E S : Set V}

def guarded (G Q : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := Q.Adj x y ∨ (G.Adj x y ∧ ¬ (x ∈ S ∧ y ∈ S))
  symm := by
    constructor
    rintro x y (e|⟨e,h⟩)
    · exact .inl e.symm
    · exact .inr ⟨e.symm,fun f => h f.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun e => e.1.ne rfl)⟩

lemma guarded_of_exact (ok : K ≤ G ⊔ Q)
    (exactOn : ∀ x ∈ S, ∀ y ∈ S, K.Adj x y → Q.Adj x y) :
    K ≤ guarded G Q S := by
  intro x y e
  by_cases hs : x ∈ S ∧ y ∈ S
  · exact .inl (exactOn x hs.1 y hs.2 e)
  · exact (ok e).elim (fun f => .inr ⟨f,hs⟩) Or.inl

lemma guarded_allowed (ok : K ≤ guarded G Q S) : K ≤ G ⊔ Q :=
  fun _ _ e => (ok e).elim Or.inr (fun f => .inl f.1)

lemma guarded_exact (ok : K ≤ guarded G Q S) (kept : Q ≤ K)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : K.Adj x y ↔ Q.Adj x y :=
  ⟨fun e => (ok e).resolve_right (fun f => f.2 ⟨hx,hy⟩),fun e => kept e⟩

def Ready (r : V → ℕ) (c : ℕ) (R A H J₀ : SimpleGraph V) (B T E : Set V) : Prop :=
  ∃ K L, A ≤ K ∧ K ≤ H ∧ L ≤ J₀ ∧ Nonempty (Panel r c R K L B T E)

namespace Ready

lemma weaken (a : Ready r c R A H J₀ B T E) {A' H' : SimpleGraph V}
    (lo : A' ≤ A) (hi : H ≤ H') : Ready r c R A' H' J₀ B T E := by
  obtain ⟨K,L,l,h,p⟩ := a
  exact ⟨K,L,lo.trans l,h.trans hi,p⟩

lemma enlarge {J₁ : SimpleGraph V} (a : Ready r c R A H J₀ B T E) (hi : J₀ ≤ J₁) :
    Ready r c R A H J₁ B T E := by
  obtain ⟨K,L,l,h,e,p⟩ := a
  exact ⟨K,L,l,h,e.trans hi,p⟩

lemma guard [Finite V] (a : Ready r c R A G J₀ B T E) (off : Disjoint B S) :
    Ready r c R A (guarded G Q S) J₀ B T E := by
  obtain ⟨K,L,l,h,short,⟨p⟩⟩ := a
  refine ⟨K,L,l,?_,short,⟨p⟩⟩
  exact fun _ _ e => .inr ⟨h e,fun f => Set.disjoint_left.mp off (p.fixed.adj e) f.1⟩

variable [Fintype V]

lemma join {A' : SimpleGraph V} {B' T' E' : Set V} (a : Ready r c R A H J₀ B T E)
    (b : Ready r c R A' H J₀ B' T' E') (off : Disjoint B B') :
    Ready r c R (A ⊔ A') H J₀ (B ∪ B') (T ∪ T') (E ∪ E') := by
  obtain ⟨K,L,l,h,short,⟨p⟩⟩ := a
  obtain ⟨K',L',l',h',short',⟨p'⟩⟩ := b
  exact ⟨_,_,sup_le_sup l l',sup_le h h',sup_le short short',⟨p.join p' off⟩⟩

lemma family [Finite J] {A : J → SimpleGraph V} {B T E : J → Set V}
    (a : ∀ i, Ready r c R (A i) H J₀ (B i) (T i) (E i))
    (off : Pairwise fun i j => Disjoint (B i) (B j)) :
    Ready r c R (⨆ i, A i) H J₀ (⋃ i, B i) (⋃ i, T i) (⋃ i, E i) := by
  unfold Ready at a
  choose K L h using a
  exact ⟨_,_,iSup_mono fun i => (h i).1,iSup_le fun i => (h i).2.1,
    iSup_le fun i => (h i).2.2.1,Panel.family (fun i => (h i).2.2.2) off⟩

end Ready

end VTHam.Join.Cancel
