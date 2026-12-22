import VTHam.Join.Panel

/-! # Combining the disjoint stages of a table -/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns
open scoped Classical

variable {V J : Type*} {K L R K' L' : SimpleGraph V}
    {T E B T' E' B' : Set V} {r : V → ℕ} {c : ℕ}

lemma valency_sup_le (K L : SimpleGraph V) (x : V) :
    valency (K ⊔ L) x ≤ valency K x + valency L x := by
  simp only [valency,neighborSet_sup]
  exact_mod_cast Set.ncard_union_le (K.neighborSet x) (L.neighborSet x)

namespace Panel

def empty (r : V → ℕ) (c : ℕ) (R : SimpleGraph V) :
    Panel r c R ⊥ ⊥ ∅ ∅ ∅ where
  fixed := by
    simp only [Set.union_empty]
    exact Segments.of_matching (by funext x; simp [valency,mass])
  apart := disjoint_empty _
  small x := by simp [mass,valency]
  mate := id
  stays h := h
  back _ := rfl
  ne := by simp
  terminal h := h
  path _ := .rfl
  short _ := ⟨.nil,by simp⟩
  rise := by simp
  gate := by simp

variable [Fintype V]

/-- The graph L may retain all insertion edges. In either family the
degree reserved for adding the ordinary cycles is still available. -/
def join (a : Panel r c R K L B T E) (b : Panel r c R K' L' B' T' E')
    (dis : Disjoint B B') :
    Panel r c R (K ⊔ K') (L ⊔ L') (B ∪ B') (T ∪ T') (E ∪ E') := by
  let f (x : V) := if x ∈ B then a.mate x else b.mate x
  have left {x} (h : x ∈ T ∪ E) : f x = a.mate x := by simp [f,a.fixed.ends h]
  have right {x} (h : x ∈ T' ∪ E') : f x = b.mate x := by
    simp [f,Set.disjoint_right.mp dis (b.fixed.ends h)]
  have perm : T ∪ T' ∪ (E ∪ E') = T ∪ E ∪ (T' ∪ E') := by
    ext; simp only [Set.mem_union]; tauto
  have split {x} (h : x ∈ T ∪ T' ∪ (E ∪ E')) : x ∈ T ∪ E ∨ x ∈ T' ∪ E' := by
    rw [perm] at h
    exact h
  have se := dis.mono a.fixed.ends b.fixed.ends
  have da {x} (h : x ∈ T ∪ E) : x ∉ T' := fun e => Set.disjoint_left.mp se h (.inl e)
  have db {x} (h : x ∈ T' ∪ E') : x ∉ T := fun e => Set.disjoint_right.mp se h (.inl e)
  refine ⟨?_,?_,?_,f,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [perm]
    exact a.fixed.combine b.fixed dis
  · refine Set.disjoint_left.mpr ?_
    rintro x (h|h) (g|g)
    · exact Set.disjoint_left.mp a.apart h g
    · exact db (.inr g) h
    · exact da (.inr g) h
    · exact Set.disjoint_left.mp b.apart h g
  · intro x
    rw [perm,mass_union se,mass_union dis]
    have := valency_sup_le L L' x
    have ha := a.small x
    have hb := b.small x
    omega
  · intro x h
    rw [perm]
    rcases split h with e | e
    · rw [left e]; exact .inl (a.stays e)
    · rw [right e]; exact .inr (b.stays e)
  · intro x h
    rcases split h with e | e
    · rw [left e,left (a.stays e),a.back e]
    · rw [right e,right (b.stays e),b.back e]
  · intro x h
    rcases split h with e | e
    · rw [left e]; exact a.ne e
    · rw [right e]; exact b.ne e
  · rintro x (h|h)
    · rw [left (.inr h)]; exact .inl (a.terminal h)
    · rw [right (.inr h)]; exact .inr (b.terminal h)
  · intro x h
    rcases split h with e | e
    · rw [left e]; exact (a.path e).mono le_sup_left
    · rw [right e]; exact (b.path e).mono le_sup_right
  · intro x h
    rcases split h with e | e
    · rw [left e]; exact hop_mono (a.short e) le_sup_left
    · rw [right e]; exact hop_mono (b.short e) le_sup_right
  · rintro x (h|h) hm
    · rw [left (.inl h)] at hm ⊢
      exact a.rise h (hm.resolve_right (da (a.stays (.inl h))))
    · rw [right (.inl h)] at hm ⊢
      exact b.rise h (hm.resolve_left (db (b.stays (.inl h))))
  · rintro x y (h|h) e
    · obtain ⟨hy,le⟩ := a.gate h e
      rw [left (.inr h),left (.inr hy)]
      exact ⟨.inl hy,le⟩
    · obtain ⟨hy,le⟩ := b.gate h e
      rw [right (.inr h),right (.inr hy)]
      exact ⟨.inr hy,le⟩

theorem family [Finite J] {K L : J → SimpleGraph V} {B T E : J → Set V}
    (a : ∀ i, Nonempty (Panel r c R (K i) (L i) (B i) (T i) (E i)))
    (dis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Nonempty (Panel r c R (⨆ i, K i) (⨆ i, L i) (⋃ i, B i) (⋃ i, T i) (⋃ i, E i)) := by
  have one (s : Finset J) : Nonempty
      (Panel r c R (⨆ i ∈ s, K i) (⨆ i ∈ s, L i) (⋃ i ∈ s, B i) (⋃ i ∈ s, T i) (⋃ i ∈ s, E i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      exact ⟨Panel.empty r c R⟩
    | @insert i s hi ih =>
      have off : Disjoint (B i) (⋃ j ∈ s, B j) := by
        refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj => ?_
        exact dis (fun e => hi (e.symm ▸ hj))
      simp only [Finset.set_biUnion_insert,Finset.iSup_insert]
      exact ⟨(a i).some.join ih.some off⟩
  let _ := Fintype.ofFinite J
  simpa using one Finset.univ

end Panel

end VTHam.Join.Cancel
