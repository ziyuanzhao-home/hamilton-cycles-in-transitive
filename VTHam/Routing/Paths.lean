import VTHam.Routing.Chase
import VTHam.Routing.Representatives
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
Disjoint paths from large lists to different blocks. We reserve the
whole final block when asserting disjointness, not just the last vertex.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Routing

variable {V I B : Type*} {R Z : Set V} {G : SimpleGraph V}
    {L : I → Set V} {P : B → Set V} {b : ℕ}

def used (f : I ⊕ R → B ⊕ R) (i : I) : Set V :=
  {v | ∃ hv : v ∈ R, Visits f i (.inr ⟨v, hv⟩)}

theorem used_disjoint {f : I ⊕ R → B ⊕ R} (hf : Function.Injective f) :
    Pairwise (fun i j ↦ Disjoint (used f i) (used f j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨_, h⟩ ⟨_, k⟩
  exact hij (Visits.same hf h k)

theorem walk_to_row {f : I ⊕ R → B ⊕ R} (good : ∀ x, f x ∈ targets G L P x)
    {i : I} {x} (h : Visits f i x) :
    ∀ y ∈ row G L x, ∃ a ∈ L i, ∃ p : G.Walk a y, ∀ v ∈ p.support, v = y ∨ v ∈ used f i := by
  induction h with
  | start =>
    intro y hy
    exact ⟨y, hy, .nil, by simp⟩
  | @step x r hx he ih =>
    intro y hy
    obtain ⟨u, hu, hpart⟩ := good x
    rw [he] at hpart
    change u = r.val at hpart
    subst u
    obtain ⟨a, ha, p, hp⟩ := ih r.val hu
    have hr : r.val ∈ used f i := ⟨r.property, .step hx he⟩
    have old (v) (hv : v ∈ p.support) : v ∈ used f i := by
      rcases hp v hv with rfl | h
      · exact hr
      · exact h
    change r.val = y ∨ G.Adj r.val y at hy
    rcases hy with rfl | ha'
    · exact ⟨a, ha, p, hp⟩
    · refine ⟨a, ha, p.concat ha', ?_⟩
      intro v hv
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      exact hv.elim (fun hv' ↦ Or.inr (old v hv')) Or.inl

structure Route (G : SimpleGraph V) (R : Set V) (P : B → Set V) (A : Set V) where
  first : V
  last : V
  block : B
  listed : first ∈ A
  final_mem : last ∈ P block
  path : G.Walk first last
  simple : path.IsPath
  before : ∀ v ∈ path.support, v = last ∨ v ∈ R

def Route.area {A : Set V} (q : Route G R P A) := {v | v ∈ q.path.support} ∪ P q.block

lemma Route.first_mem {A : Set V} (q : Route G R P A) : q.first ∈ q.area :=
  Or.inl q.path.start_mem_support

lemma Route.last_mem {A : Set V} (q : Route G R P A) : q.last ∈ q.area :=
  Or.inr q.final_mem

lemma Route.inside {A : Set V} (q : Route G R P A) (pk : Packing Z R P b) :
    q.area ⊆ Z := by
  rintro v (h | h)
  · rcases q.before v h with rfl | hr
    · exact pk.inside _ q.final_mem
    · exact pk.outside hr
  · exact pk.inside _ h

structure Routes (G : SimpleGraph V) (R : Set V) (P : B → Set V) (L : I → Set V) where
  get : ∀ i, Route G R P (L i)
  distinct : Function.Injective (fun i ↦ (get i).block)
  disjoint : Pairwise (fun i j ↦ Disjoint (get i).area (get j).area)

theorem Routes.first_injective (q : Routes G R P L) :
    Function.Injective (fun i ↦ (q.get i).first) := by
  intro i j h
  by_contra hij
  change (q.get i).first = (q.get j).first at h
  apply Set.disjoint_left.mp (q.disjoint hij) (q.get i).first_mem
  rw [h]
  exact (q.get j).first_mem

def Routes.restrict {J : Type*} (q : Routes G R P L) (f : J → I)
    (hf : Function.Injective f) : Routes G R P (fun j ↦ L (f j)) where
  get j := q.get (f j)
  distinct := q.distinct.comp hf
  disjoint _ _ hij := q.disjoint (hf.ne hij)

theorem Route.meets_block {A : Set V} (q : Route G R P A) (pk : Packing Z R P b)
    (v : V) (hv : v ∈ q.path.support) (hb : v ∈ P q.block) : v = q.last := by
  rcases q.before v hv with e | hr
  · exact e
  · exact False.elim (Set.disjoint_left.mp (pk.away _) hr hb)

theorem route_lists [Finite V] [Finite I] [Finite B]
    (pk : Packing Z R P b) (ex : Expands G Z R)
    (inside : ∀ i, L i ⊆ Z)
    (wide : ∀ s : Set I, 3 * b * s.ncard ≤ (collect L s).ncard) :
    Nonempty (Routes G R P L) := by
  classical
  obtain ⟨f, hf, good⟩ := pk.assign G ex L inside wide
  obtain ⟨j, hj, endpt⟩ := disjoint_terminals hf
  have piece (i : I) : ∃ q : Route G R P (L i),
      q.block = j i ∧ q.area ⊆ used f i ∪ P (j i) := by
    obtain ⟨x, hx, he⟩ := endpt i
    obtain ⟨y, hy, hpart⟩ := good x
    rw [he] at hpart
    change y ∈ P (j i) at hpart
    obtain ⟨a, ha, p, hp⟩ := walk_to_row good hx y hy
    have hs (v) (hv : v ∈ p.toPath.val.support) : v = y ∨ v ∈ used f i :=
      hp v (p.support_toPath_subset_support hv)
    refine ⟨⟨a, y, j i, ha, hpart, p.toPath.val, p.toPath.property, ?_⟩, rfl, ?_⟩
    · intro v hv
      exact (hs v hv).imp_right (fun h ↦ h.choose)
    · rintro v (hv | hv)
      · rcases hs v hv with rfl | h
        · exact Or.inr hpart
        · exact Or.inl h
      · exact Or.inr hv
  choose q hq sub using piece
  refine ⟨q, ?_, ?_⟩
  · intro i k he
    exact hj ((hq i).symm.trans (he.trans (hq k)))
  · intro i k hik
    apply Disjoint.mono (sub i) (sub k)
    rw [Set.disjoint_left]
    rintro v (vi | vi) (vk | vk)
    · exact Set.disjoint_left.mp (used_disjoint hf hik) vi vk
    · exact Set.disjoint_left.mp (pk.away _) vi.choose vk
    · exact Set.disjoint_left.mp (pk.away _) vk.choose vi
    · exact Set.disjoint_left.mp (pk.separated (hj.ne hik)) vi vk

end VTHam.Routing
