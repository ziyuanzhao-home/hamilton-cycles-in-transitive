import VTHam.Exits.Sparse
import VTHam.Exits.Growth

/-!
The end-count version of the short cycle argument. To each vertex of
level i we assign a single retained path. All sons are counted before
discarding close returns. An unavailable son would already yield a
short sparse cycle, even when the attempted last step fails the test.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V W : Type*} [Finite V] [Finite W]

lemma ncard_disjoint_union {S : Set W} (f : S → Set V)
    (disj : Pairwise (fun x y ↦ Disjoint (f x) (f y))) {d : ℕ}
    (h : ∀ x, d ≤ (f x).ncard) : d * S.ncard ≤ (⋃ x, f x).ncard := by
  let _ := Fintype.ofFinite ↥S
  rw [Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) disj, finsum_eq_sum_of_fintype]
  have low := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ h x)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Set.fintypeCard_eq_ncard, Nat.mul_comm S.ncard d] using low

namespace Short

variable {Γ J : SimpleGraph V} {D M : ℕ} {U : Set V} {a : V}

def rejects (Γ J : SimpleGraph V) (U : Set V) (a : V) (i j : ℕ) : Set V :=
  ⋃ x : Level Γ J U a j, ball J x.val ((i + 1 - j) / 100)

lemma rejection_count (d : 8 ≤ D) (deg : ∀ x, (J.neighborSet x).ncard + 1 ≤ D ^ 10)
    (Γ : SimpleGraph V) (U : Set V) (a : V) (i : ℕ) :
    (⋃ j ∈ Finset.range (i + 1), rejects Γ J U a i j).ncard ≤
      loss (fun j ↦ (Level Γ J U a j).ncard) D i := by
  refine ((Finset.range (i + 1)).set_ncard_biUnion_le _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  have le : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.mul_comm]
  exact ncard_cover _ (fun x ↦ ball J x ((i + 1 - j) / 100))
    (fun x _ ↦ (ball_bound deg _ x).trans (volume_bound d le))

lemma level_count (d : 8 ≤ D) (deg : ∀ x, (J.neighborSet x).ncard + 1 ≤ D ^ 10)
    (lo : ∀ x ∈ U, 2 * D ≤ (Γ.neighborSet x ∩ U).ncard)
    (none : NoneFound Γ J U (2 * (Nat.log 2 M + 2))) (a : V)
    (i : ℕ) (hi : i ≤ Nat.log 2 M) :
    (2 * D - 1) * (Level Γ J U a i).ncard ≤ (Level Γ J U a (i + 1)).ncard +
      loss (fun j ↦ (Level Γ J U a j).ncard) D i := by
  let S := Level Γ J U a i
  choose p path len sub good using fun x : S ↦ x.property
  let sons (x : S) := (Γ.neighborSet x.val ∩ U) \ {(p x).reverse.snd}
  have fresh (x : S) {z} (hz : z ∈ sons x) : z ∉ (p x).support := by
    refine none.fresh (path x) (good x) (sub x) ?_ hz.1.1 hz.2
    rw [len]
    omega
  have dis : Pairwise (fun x y ↦ Disjoint (sons x) (sons y)) := by
    intro x y hn
    refine Set.disjoint_left.mpr (fun z hx hy ↦ hn (Subtype.ext ?_))
    refine none.collision (path x) (path y) (good x) (good y) (sub x) (sub y) ?_
      hx.1.2 hx.1.1 hy.1.1 (fresh x hx) (fresh y hy)
    rw [len, len]
    omega
  have many (x : S) : 2 * D - 1 ≤ (sons x).ncard := by
    have cover : Γ.neighborSet x.val ∩ U ⊆ insert (p x).reverse.snd (sons x) := by
      intro y hy
      by_cases eq : y = (p x).reverse.snd
      · exact .inl eq
      · exact .inr ⟨hy, eq⟩
    have h := (lo _ (sub x (p x).end_mem_support)).trans
      ((Set.ncard_le_ncard cover).trans (Set.ncard_insert_le _ _))
    omega
  have classify : (⋃ x, sons x) ⊆ Level Γ J U a (i + 1) ∪
      ⋃ j ∈ Finset.range (i + 1), rejects Γ J U a i j := by
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    have h := (good x).longer (path x) (sub x) hx.1.1 hx.1.2 (fresh x hx)
    rw [len] at h
    rcases h with ok | ⟨j, hj, v, hv, bad⟩
    · exact .inl ok
    · right
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        Set.mem_iUnion.mpr ⟨⟨v, hv⟩, bad⟩⟩
  exact (ncard_disjoint_union sons dis many).trans ((Set.ncard_le_ncard classify).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (rejection_count d deg Γ U a i) _)))

/-- A short sparse cycle in any nonempty patch U. Γ and J have the
same ambient type, and vertices of J outside U are fully allowed in
the distances. Even the containment Γ ≤ J is unnecessary. -/
theorem cycle (d : 8 ≤ D) (deg : ∀ x, (J.neighborSet x).ncard + 1 ≤ D ^ 10)
    (ne : U.Nonempty) (size : U.ncard ≤ M)
    (lo : ∀ x ∈ U, 2 * D ≤ (Γ.neighborSet x ∩ U).ncard) :
    ∃ x, ∃ p : Γ.Walk x x, p.IsCycle ∧ vertices p ⊆ U ∧
      (vertices p).ncard ≤ 2 * (Nat.log 2 M + 2) ∧ Sparse J (vertices p) := by
  by_contra! no
  have none : NoneFound Γ J U (2 * (Nat.log 2 M + 2)) :=
    fun x p hc sub sm sp ↦ no x p hc sub sm sp
  obtain ⟨a, ha⟩ := ne
  apply growth (fun j ↦ (Level Γ J U a j).ncard) d _ _ (level_count d deg lo none a)
  · have h : a ∈ Level Γ J U a 0 := by
      refine ⟨.nil, Walk.IsPath.nil, rfl, ?_, good_nil _ _⟩
      simpa [vertices] using ha
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, h⟩
  · intro j
    refine (Set.ncard_le_ncard ?_).trans size
    rintro x ⟨p, _, _, sub, _⟩
    exact sub p.end_mem_support

end Short
end VTHam.Exits
