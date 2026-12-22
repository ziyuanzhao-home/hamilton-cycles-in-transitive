import VTHam.Join.Direction

/-!
# Temporarily removing the prescribed gate pairs

Before restoring their prescribed edges, the two gate vertices are
separate tips, both in the first channel. This gives the link matching
needed for the short-walk test.
-/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Target
open scoped Classical

variable {V : Type*} {U D I T P A : Set V}
    {G F H : SimpleGraph V} {σ : V → ℝ} {x y : V}

lemma Site.remove_pairs (h : Site U D I T P) : Site U D I (T ∪ P) ∅ := by
  refine ⟨h.channels,?_,?_,by simp⟩
  · simp only [Set.union_empty,← Set.union_assoc]
    exact h.columns
  · refine Set.disjoint_left.mpr ?_
    rintro v (hv|hv) hi
    · exact Set.disjoint_left.mp h.tips hv hi
    · exact Set.disjoint_left.mp h.pairs hv (.inl hi)

lemma enlarge {P : Set V} (sub : A ⊆ T) : A ∪ P ⊆ T ∪ P :=
  fun _ h => h.imp (fun hx => sub hx) id

variable [Fintype V]

def firstDemand (I A P : Set V) := copies (withPairs I A P)
def secondDemand (I T A : Set V) := copies (channel I (T \ A))

lemma demand_first (I A P : Set V) :
    firstDemand I A P = fun v => load (mass I) A v + mass P v :=
  copies_withPairs I A P

lemma demand_second (I T A : Set V) :
    secondDemand I T A = load (mass I) (T \ A) :=
  copies_other I T A

lemma Site.first_clean (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F) :
    Realized G U (firstDemand I (A ∪ P) ∅) F := by
  have eq : firstDemand I (A ∪ P) ∅ = copies (withPairs I A P) := by
    rw [demand_first,copies_withPairs]
    funext v
    by_cases hp : v ∈ P
    · have ha : v ∉ A := fun e => Set.disjoint_left.mp h.pairs hp (.inr (sub e))
      simp [mass,load,hp,ha]
    · simp [mass,load,hp]
  rw [eq]
  exact first

lemma Site.second_clean (h : Site U D I T P)
    (second : Realized G D (copies (channel I (T \ A))) H) :
    Realized G D (secondDemand I (T ∪ P) (A ∪ P)) H := by
  have eq : (T ∪ P) \ (A ∪ P) = T \ A := by
    ext v
    simp only [Set.mem_sdiff,Set.mem_union]
    have hn : v ∈ T → v ∉ P := fun ht hp => Set.disjoint_left.mp h.pairs hp (.inr ht)
    tauto
  rw [demand_second,eq,← copies_other]
  exact second

omit [Fintype V] in
lemma empty_valency : valency (⊥ : SimpleGraph V) = mass ∅ := by
  funext v
  simp [valency,mass]

theorem Site.unpaired (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H) :
    Links (F ⊔ H) (U ∪ D ∪ (T ∪ P)) I := by
  have hu := h.remove_pairs.links (enlarge sub)
    (h.first_clean sub first) (h.second_clean second) (empty_valency (V := V))
  rwa [sup_bot_eq,Set.union_empty] at hu

theorem Site.unpaired_through (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H)
    (side : Cross σ G) (e : (endPairs (F ⊔ H)).Adj x y)
    (hx : x ∈ U ∪ D) (hy : y ∈ U ∪ D) :
    column σ U x = -column σ U y := by
  exact h.remove_pairs.through (enlarge sub) (h.first_clean sub first)
    (h.second_clean second) empty_valency bot_le side (by rw [sup_bot_eq]; exact e) hx hy

theorem Site.unpaired_tip (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H)
    (e : (endPairs (F ⊔ H)).Adj x y) (hx : x ∈ T ∪ P) :
    (x ∈ A ∪ P ∧ y ∈ U ∧ F.Adj x y) ∨ (x ∉ A ∪ P ∧ y ∈ D ∧ H.Adj x y) := by
  exact h.remove_pairs.tip (enlarge sub) (h.first_clean sub first)
    (h.second_clean second) empty_valency (by rw [sup_bot_eq]; exact e) hx

end VTHam.Join.Cancel
