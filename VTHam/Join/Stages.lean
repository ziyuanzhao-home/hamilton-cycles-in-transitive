import VTHam.Join.Panel
import VTHam.Join.Mates

/-!
# Return paths and individual insertion steps as fixed panels

At a held A-pair, both ends are attached by the first matching.
The colour difference therefore enforces the same rank inequality
as a through connection. Ordinary tips have no such obligation.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Set SimpleGraph Columns Target
open scoped Classical

variable {V : Type*} [Fintype V] {T I U D Y P A : Set V} {K R G H F : SimpleGraph V}
    {r : V → ℕ} {c : ℕ} {σ : V → ℝ}

namespace Panel

/-- Column zero may contain an arbitrarily long return path. Its
suppressed edge is used even if the path includes a prescribed pair. -/
def zero (R : SimpleGraph V) (h : Links K T I) (high : ∀ x ∈ T, c ≤ r x + r x) :
    Panel r c R K (endPairs K) (T ∪ I) T ∅ := by
  have asT {x} (hx : x ∈ T ∪ (∅ : Set V)) : x ∈ T := hx.resolve_right id
  refine ⟨?_,disjoint_empty _,?_,otherEnd (endPairs K),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Set.union_empty]
    exact Segments.of_links h
  · intro x
    rw [h.paired,Set.union_empty,mass_union h.apart]
    unfold mass
    split_ifs <;> omega
  · intro x hx
    exact .inl (otherEnd_stays h.paired (asT hx))
  · exact fun hx => otherEnd_back h.paired _
  · exact fun hx => (otherEnd_adj h.paired (asT hx)).ne
  · exact fun hx => False.elim hx
  · exact fun hx => (otherEnd_adj h.paired (asT hx)).2.2.2
  · exact fun hx => ⟨.cons (otherEnd_adj h.paired (asT hx)) .nil,by simp⟩
  · intro x hx hy
    have := high x hx
    have h' := high _ hy
    omega
  · exact fun hx => False.elim hx

/-- A-side return paths are simply a perfect matching. -/
def zeroMatching (R : SimpleGraph V) (d : valency K = mass T)
    (high : ∀ x ∈ T, c ≤ r x + r x) :
    Panel r c R K K T T ∅ where
  fixed := by rw [Set.union_empty]; exact Segments.of_matching d
  apart := disjoint_empty _
  small x := by rw [d,Set.union_empty]; omega
  mate := otherEnd K
  stays h := .inl (otherEnd_stays d (h.resolve_right id))
  back _ := otherEnd_back d _
  ne h := (otherEnd_adj d (h.resolve_right id)).ne
  terminal h := False.elim h
  path h := (otherEnd_adj d (h.resolve_right id)).reachable
  short h := ⟨.cons (otherEnd_adj d (h.resolve_right id)) .nil,by simp⟩
  rise hx hy := by
    have := high _ hx
    have h' := high _ hy
    omega
  gate h := False.elim h

end Panel

/-- This test uses only the two physical columns and their signs. -/
def RankTest (r : V → ℕ) (c : ℕ) (σ : V → ℝ) (U D : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ U ∪ D → y ∈ U ∪ D → column σ U x = -column σ U y → c ≤ r x + r y

omit [Fintype V] in
lemma rankTest {N i : ℕ} (hi : i+1 < N)
    (rank : ∀ x ∈ U ∪ D, r x = if column σ U x = 1 then railRank N i true
      else railRank N (i+1) false) :
    RankTest r (2*N) σ U D := by
  intro x y hx hy he
  have signs : column σ U y = 1 ∨ column σ U y = -1 := by
    unfold column polarity
    split_ifs <;> omega
  rw [rank x hx,rank y hy,he]
  rcases signs with h|h <;> simp [h,railRank] <;> omega

/-- Before the bits are chosen, the held pairs have not been put back.
All tips and both ends of each held pair are terminals. -/
def Site.panel (h : Site U D I Y P) (sub : A ⊆ Y)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (Y \ A))) H)
    (side : Cross σ G) (test : RankTest r c σ U D)
    (gates : ∀ ⦃x y⦄, x ∈ Y ∪ P → R.Adj x y → x ∈ P ∧ y ∈ P ∧ G.Adj x y) :
    Panel r c R (F ⊔ H) (F ⊔ H) (U ∪ D ∪ (Y ∪ P) ∪ I) (U ∪ D) (Y ∪ P) := by
  have paths := h.unpaired sub first second
  let m := otherEnd (endPairs (F ⊔ H))
  have pair {x} (hx : x ∈ U ∪ D ∪ (Y ∪ P)) : (endPairs (F ⊔ H)).Adj x (m x) :=
    otherEnd_adj paths.paired hx
  have byPair {x} (hx : x ∈ P) : m x ∈ U ∧ F.Adj x (m x) := by
    have ht : x ∈ Y ∪ P := .inr hx
    rcases h.unpaired_tip sub first second (pair (.inr ht)) ht with hh | hh
    · exact hh.2
    · exact (hh.1 (.inr hx)).elim
  have hit : ∀ ⦃x y⦄, (F ⊔ H).Adj x y → x ∈ U ∪ D ∪ (Y ∪ P) ∨ y ∈ U ∪ D ∪ (Y ∪ P) := by
    rintro x y (e|e)
    · exact (first.contact e).imp (fun h => .inl (.inl h)) (fun h => .inl (.inl h))
    · exact (second.contact e).imp (fun h => .inl (.inr h)) (fun h => .inl (.inr h))
  have apart : Disjoint (U ∪ D) (Y ∪ P) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx (hy|hy)
    · exact (h.outer hx).2.1 hy
    · exact (h.outer hx).2.2 hy
  refine ⟨Segments.of_links paths,apart,fun x => (Segments.of_links paths).degree x |>.le,
    m,fun hx => (paths.pair_members (pair hx)).2,fun _ => otherEnd_back paths.paired _,
    fun hx => (pair hx).ne,?_,fun hx => (pair hx).2.2.2,?_,?_,?_⟩
  · intro x hx
    rcases h.unpaired_tip sub first second (pair (.inr hx)) hx with hh | hh
    · exact .inl hh.2.1
    · exact .inr hh.2.1
  · intro x hx
    obtain ⟨q,hq⟩ := paths.two hit (pair hx)
    exact ⟨q,by omega⟩
  · intro x hx hy
    exact test hx hy (h.unpaired_through sub first second side (pair (.inl hx)) hx hy)
  · intro x y hx e
    obtain ⟨ex,ey,g⟩ := gates hx e
    obtain ⟨mx,fx⟩ := byPair ex
    obtain ⟨my,fy⟩ := byPair ey
    refine ⟨.inr ey,test (.inl mx) (.inl my) ?_⟩
    have f := side (first.allowed fx)
    have t := side (first.allowed fy)
    have u := side g
    have neg : σ (m x) = 1 ↔ σ (m y) ≠ 1 := by tauto
    simp only [column,mx,my,ite_true,polarity]
    by_cases hh : σ (m x) = 1
    · simp [hh,neg.mp hh]
    · have eq : σ (m y) = 1 := by tauto
      simp [hh,eq]

end VTHam.Join.Cancel
