import VTHam.Join.Links

/-! # Return paths through all released and frozen vertices -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Target
open VTHam.Layers.Hall
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G F P : SimpleGraph V} {U I : Set V} {W S : Finset V}

lemma return_debit (hp : Matching S P) (hs : S ⊆ W) (sep : Disjoint I (↑W : Set V))
    (v : V) :
    copies (returning I W P) v + valency P v = 2 * mass (I ∪ ↑W) v := by
  rw [returning_count,valency,ncard_neighborSet]
  by_cases hw : v ∈ W
  · have hn := Set.disjoint_right.mp sep (show v ∈ (↑W : Set V) from hw)
    have h := hp.degree_le v
    simp [number,mass,hw,hn]
    omega
  · have h0 := hp.supported.degree_zero (show v ∉ S from fun hv => hw (hs hv))
    simp [number,mass,hw,h0]

lemma return_off (off : Disjoint U (I ∪ ↑W : Set V))
    (i : (I × Bool) ⊕ Frozen W P) : returning I W P i ∉ U := by
  apply Set.disjoint_right.mp off
  rcases i with x | x
  · exact Or.inl x.1.property
  · exact Or.inr (frozen_inside x)

lemma returning_links (hp : Matching S P) (hs : S ⊆ W)
    (sep : Disjoint I (↑W : Set V)) (off : Disjoint U (I ∪ ↑W : Set V))
    (h : Realized G U (copies (returning I W P)) F) :
    Links (F ⊔ P) U (I ∪ ↑W) ∧ (F ⊔ P) ≤ G ⊔ P ∧
      ∀ x ∈ I ∪ (↑W : Set V), ∀ y ∈ I ∪ (↑W : Set V), (F ⊔ P).Adj x y ↔ P.Adj x y := by
  refine restore_pairs h off ?_ ?_ (return_debit hp hs sep)
  · intro x hx
    obtain ⟨y,he⟩ := P.mem_support.mp hx
    exact Or.inr (hs (hp.supported he).1)
  · intro v
    rw [valency,ncard_neighborSet]
    exact_mod_cast hp.degree_le v

/-- With the actual output of the layer matching theorem, the unused
reserve and the frozen vertices are disjointly absorbed. The induced
prescription and the pairing of the column are explicit. -/
theorem return_paths (hp : Matching S P) (hs : S ⊆ W)
    (sep : Disjoint I (↑W : Set V)) (off : Disjoint U (I ∪ ↑W : Set V))
    {H : SimpleGraph U} {L : (I × Bool) ⊕ Frozen W P → U → Prop}
    (inner : ∀ ⦃u v⦄, H.Adj u v → G.Adj u.val v.val)
    (outer : ∀ i u, L i u → G.Adj (returning I W P i) u.val)
    (matching : ∃ m : (adjoin H L).Subgraph, m.IsPerfectMatching) :
    ∃ T, Links T U (I ∪ ↑W) ∧ T ≤ G ⊔ P ∧ valency (endPairs T) = mass U ∧
      ∀ x ∈ S, ∀ y ∈ S, (T.Adj x y ↔ P.Adj x y) := by
  obtain ⟨F,hF⟩ := realize (return_off off) inner outer matching
  obtain ⟨hl,hle,hi⟩ := returning_links hp hs sep off hF
  exact ⟨_,hl,hle,hl.paired,fun x hx y hy => hi x (.inr (hs hx)) y (.inr (hs hy))⟩

end VTHam.Join.Cancel
