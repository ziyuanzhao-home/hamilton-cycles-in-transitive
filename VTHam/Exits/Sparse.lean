import VTHam.Exits.Balls

/-!
Uniqueness of short root paths in the absence of a suitable gate.
The hypotheses concern only one or two paths at a time. In particular,
we do not have to construct a whole rooted tree as a Lean object.
-/

namespace VTHam.Exits.Short

open SimpleGraph
open scoped Classical

variable {V : Type*} {Γ J : SimpleGraph V} {A U : Set V} {N : ℕ}
    {a x y z : V}

def Sparse (J : SimpleGraph V) (A : Set V) : Prop :=
  ∀ v s, (A ∩ ball J v s).ncard ≤ 500 * (1 + s)

def NoneFound (Γ J : SimpleGraph V) (U : Set V) (N : ℕ) : Prop :=
  ∀ x (p : Γ.Walk x x), p.IsCycle → vertices p ⊆ U →
    (vertices p).ncard ≤ N → Sparse J (vertices p) → False

/-- The possible ends of retained root paths at depth i. -/
def Level (Γ J : SimpleGraph V) (U : Set V) (a : V) (i : ℕ) : Set V :=
  {v | ∃ p : Γ.Walk a v, p.IsPath ∧ p.length = i ∧ vertices p ⊆ U ∧ Good J p}

lemma Good.prefix {p : Γ.Walk a x} (g : Good J p) (hp : p.IsPath)
    (inside : vertices p ⊆ U) {i : ℕ} (hi : i ≤ p.length) :
    p.getVert i ∈ Level Γ J U a i := by
  refine ⟨_, hp.take i, (Walk.take_length _ _).trans (inf_eq_left.mpr hi), ?_, g.take i⟩
  intro w hw
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  rw [Walk.take_getVert]
  exact inside (p.getVert_mem_support _)

lemma Good.longer {p : Γ.Walk a x} (g : Good J p) (hp : p.IsPath)
    (inside : vertices p ⊆ U) (e : Γ.Adj x y) (hy : y ∈ U) (fresh : y ∉ p.support) :
    y ∈ Level Γ J U a (p.length + 1) ∨
      ∃ i ≤ p.length, ∃ v ∈ Level Γ J U a i,
        y ∈ ball J v ((p.length + 1 - i) / 100) := by
  by_cases h : Good J (p.concat e)
  · left
    refine ⟨_, hp.concat fresh e, Walk.length_concat _ _, ?_, h⟩
    intro z hz
    change z ∈ (p.concat e).support at hz
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    exact hz.elim (fun t ↦ inside t) (fun t ↦ t.symm ▸ hy)
  · obtain ⟨i, hi, short⟩ := g.bad e h
    exact Or.inr ⟨i, hi, _, g.prefix hp inside hi, short⟩

variable [Finite V]

lemma Sparse.mono (h : Sparse J A) (sub : U ⊆ A) : Sparse J U := by
  intro v s
  exact (Set.ncard_le_ncard (Set.inter_subset_inter sub (Set.Subset.refl _))).trans (h v s)

lemma Good.two {p : Γ.Walk a x} {q : Γ.Walk a y}
    (gp : Good J p) (gq : Good J q) (z : V) :
    Sparse J (insert z (vertices p ∪ vertices q)) := by
  intro v s
  have sub : insert z (vertices p ∪ vertices q) ∩ ball J v s ⊆
      insert z ((vertices p ∩ ball J v s) ∪ (vertices q ∩ ball J v s)) := by
    rintro w ⟨hw | hw | hw, hh⟩
    · exact .inl hw
    · exact .inr (.inl ⟨hw, hh⟩)
    · exact .inr (.inr ⟨hw, hh⟩)
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
  have h := (Set.ncard_union_le _ _).trans
    (Nat.add_le_add (gp.sparse v s) (gq.sparse v s))
  omega

namespace NoneFound

variable (h : NoneFound Γ J U N)

include h in
lemma unique {u v : V} {p q : Γ.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (sp : Sparse J A) (sub : A ⊆ U) (sm : A.ncard ≤ N)
    (ip : vertices p ⊆ A) (iq : vertices q ⊆ A) : p = q := by
  by_contra ne
  obtain ⟨u', v', p', q', sp', sq', cycle⟩ := hp.exists_isCycle_of_ne hq ne
  have tr : vertices (p'.append q'.reverse) ⊆ A := by
    intro w hw
    change w ∈ (p'.append q'.reverse).support at hw
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (fun m ↦ ip (sp'.support_subset m)) (fun m ↦ iq (sq'.support_subset m))
  exact h _ _ cycle (tr.trans sub) ((Set.ncard_le_ncard tr).trans sm) (sp.mono tr)

include h in
lemma fresh {p : Γ.Walk a x} (hp : p.IsPath) (g : Good J p)
    (ip : vertices p ⊆ U) (len : p.length + 1 ≤ N)
    (e : Γ.Adj x z) (away : z ≠ p.reverse.snd) : z ∉ p.support := by
  intro hz
  have hz' : z ∈ p.reverse.support := by simpa using hz
  have sparse : Sparse J (vertices p) :=
    (g.two g z).mono (fun _ hm ↦ .inr (.inl hm))
  have sub : vertices (p.reverse.takeUntil z hz') ⊆ vertices p := by
    intro w hw
    have hm := p.reverse.support_takeUntil_subset_support hz' hw
    rwa [Walk.support_reverse, List.mem_reverse] at hm
  have adj : vertices e.toWalk ⊆ vertices p := by
    intro w hw
    change w ∈ e.toWalk.support at hw
    simp at hw
    rcases hw with rfl | rfl
    · exact p.end_mem_support
    · exact hz
  have eq := h.unique (hp.reverse.takeUntil hz') e.isPath_toWalk sparse ip
    ((vertices_size p).trans len) sub adj
  have e₁ : 1 ≤ (p.reverse.takeUntil z hz').length := by rw [eq]; exact le_rfl
  have e₂ : (p.reverse.takeUntil z hz').getVert 1 = z := by rw [eq]; rfl
  rw [Walk.getVert_takeUntil hz' e₁] at e₂
  exact away e₂.symm

include h in
lemma collision {p : Γ.Walk a x} {q : Γ.Walk a y} (hp : p.IsPath) (hq : q.IsPath)
    (gp : Good J p) (gq : Good J q) (ip : vertices p ⊆ U) (iq : vertices q ⊆ U)
    (len : p.length + q.length + 3 ≤ N) (hz : z ∈ U)
    (e : Γ.Adj x z) (f : Γ.Adj y z) (hx : z ∉ p.support) (hy : z ∉ q.support) :
    x = y := by
  let A := insert z (vertices p ∪ vertices q)
  have sub : A ⊆ U := Set.insert_subset hz (Set.union_subset ip iq)
  have size : A.ncard ≤ N := by
    refine (Set.ncard_insert_le _ _).trans ?_
    have h' := (Set.ncard_union_le _ _).trans (Nat.add_le_add (vertices_size p) (vertices_size q))
    omega
  have sub₁ : vertices (p.concat e) ⊆ A := by
    intro v hv
    change v ∈ (p.concat e).support at hv
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (fun hm ↦ .inr (.inl hm)) Or.inl
  have sub₂ : vertices (q.concat f) ⊆ A := by
    intro v hv
    change v ∈ (q.concat f).support at hv
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (fun hm ↦ .inr (.inr hm)) Or.inl
  have eq := h.unique (hp.concat hx e) (hq.concat hy f) (gp.two gq z) sub size sub₁ sub₂
  simpa only [Walk.penultimate_concat] using congrArg Walk.penultimate eq

end NoneFound
end VTHam.Exits.Short
