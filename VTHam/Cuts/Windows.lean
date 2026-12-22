import VTHam.Cuts.Track

/-!
A maximal family of disjoint lists replaces a division into nearly
equal intervals. Every three consecutive window lengths then contain
a selected cut, regardless of the choices within the lists.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Cuts.Track
variable {X E Y : Type*} {k n m L : ℕ} (T : Track X Y) (f : E → Y)

/-- The actual candidates may be restricted to the ordinary edges. -/
def Frequent (L : ℕ) : Prop :=
  ∀ x, ∃ i < L, ∃ e, T.edge (T.go x i) = f e

def window (m : ℕ) (x : X) : Set E :=
  {e | ∃ i < m, T.edge (T.go x i) = f e}

lemma large [Finite E] (h : T.Frequent f L)
    (long : T.Long k) (le : n*L ≤ k) (x : X) :
    n ≤ (T.window f (n*L) x).ncard := by
  have hit (i : Fin n) : ∃ t, i.val*L ≤ t ∧ t < (i.val+1)*L ∧
      ∃ e, T.edge (T.go x t) = f e := by
    obtain ⟨r,hr,e,he⟩ := h (T.go x (i.val*L))
    refine ⟨i.val*L+r, by omega, ?_, e, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [T.plus, he]
  choose t lo hi avail using hit
  choose e eq using avail
  have lim (i : Fin n) : t i < n*L :=
    (hi i).trans_le (Nat.mul_le_mul_right _ i.isLt)
  let pick (i : Fin n) : T.window f (n*L) x := ⟨e i, t i, lim i, eq i⟩
  have one : Function.Injective pick := by
    intro i j hij
    have same : e i = e j := congrArg Subtype.val hij
    have et := T.distinct long x ((lim i).le.trans le) ((lim j).le.trans le)
      ((eq i).trans ((congrArg f same).trans (eq j).symm))
    have ord (p q : Fin n) (lt : p < q) : t p < t q :=
      (hi p).trans_le ((Nat.mul_le_mul_right _ (show p.val+1 ≤ q.val from lt)).trans (lo q))
    rcases lt_trichotomy i j with h | h | h
    · exact ((ord i j h).ne et).elim
    · exact h
    · exact ((ord j i h).ne et.symm).elim
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ one

def Covered (chosen : Set Y) (n : ℕ) : Prop :=
  ∀ x : X, ∃ t < n, T.edge (T.go x t) ∈ chosen

structure Lists (m n : ℕ) where
  centers : Set X
  disjoint : Pairwise fun i j : centers ↦ Disjoint (T.window f m i) (T.window f m j)
  size : ∀ i : centers, n ≤ (T.window f m i).ncard
  near : ∀ x, ∃ i : centers, ¬Disjoint (T.window f m x) (T.window f m i)

theorem maximal_lists [Finite X] [Finite E] (h : T.Frequent f L)
    (long : T.Long k) (le : n*L ≤ k) (pos : 0 < n) :
    Nonempty (T.Lists f (n*L) n) := by
  let w := T.window f (n*L)
  let F : Set (Set X) := {U | U.PairwiseDisjoint w}
  have hf : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨U,hU,maxU⟩ := F.toFinite.exists_maximal hf
  have large (x) : n ≤ (w x).ncard := T.large f h long le x
  refine ⟨⟨U, ?_, fun i ↦ large i, ?_⟩⟩
  · exact fun i j ne ↦ hU i.property j.property (fun e ↦ ne (Subtype.ext e))
  intro x
  by_contra! bad
  have bigger : insert x U ∈ F := by
    rintro y (hy|hy) z (hz|hz) ne
    · exact (ne (hy.trans hz.symm)).elim
    · subst y
      exact bad ⟨z,hz⟩
    · subst z
      exact (bad ⟨y,hy⟩).symm
    · exact hU hy hz ne
  have hx : x ∈ U := maxU bigger (Set.subset_insert x U) (Set.mem_insert _ _)
  obtain ⟨e,he⟩ := Set.nonempty_of_ncard_ne_zero (pos.trans_le (large x)).ne'
  exact Set.disjoint_left.mp (bad ⟨x,hx⟩) he he

variable {T f}

lemma Lists.inhabited [Nonempty X] (q : T.Lists f m n) : Nonempty ↥q.centers := by
  obtain ⟨i,_⟩ := q.near (Classical.arbitrary X)
  exact ⟨i⟩

theorem Lists.cover (q : T.Lists f m n) {pick : q.centers → E}
    (hp : ∀ i : q.centers, pick i ∈ T.window f m i) :
    T.Covered (Set.range (f ∘ pick)) (3*m) := by
  intro x
  obtain ⟨i,hi⟩ := q.near (T.go x m)
  obtain ⟨e,⟨s,hs,es⟩,⟨t,ht,et⟩⟩ := Set.not_disjoint_iff.mp hi
  obtain ⟨p,hle,ep⟩ := hp i
  rw [← T.plus] at es
  obtain ⟨b,hb,h⟩ := T.contained (m := m) (i := m+s) (by omega) (by omega) ht
    (es.trans et.symm) hle
  exact ⟨b,hb,i,(h.trans ep).symm⟩

end VTHam.Cuts.Track
