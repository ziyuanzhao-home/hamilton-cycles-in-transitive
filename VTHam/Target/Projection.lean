import VTHam.Target.Statement

/-! # Projecting from one selected lift of each surviving vertex -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Discard all copies other than the selected copies of survivors. -/
def liftDeleted (e : V ↪ W) (X : Finset V) : Finset W := (Xᶜ.map e)ᶜ

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
lemma mem_liftSet (e : V ↪ W) (S : Finset V) (x : V) :
    e x ∈ S.map e ↔ x ∈ S := by simp

lemma mem_liftDeleted (e : V ↪ W) (X : Finset V) (x : V) :
    e x ∈ liftDeleted e X ↔ x ∈ X := by
  simp [liftDeleted]

lemma survivor_in_range (e : V ↪ W) {X : Finset V} {w : W}
    (hw : w ∉ liftDeleted e X) : w ∈ Set.range e := by
  have h : w ∈ Xᶜ.map e := by simpa only [liftDeleted, Finset.mem_compl, not_not] using hw
  obtain ⟨v,_,he⟩ := Finset.mem_map.mp h
  exact ⟨v,he⟩

/-- A completion built in the cover projects to a completion in the
original graph. No restriction on which prescribed pairs are true is used. -/
theorem Completion.project {G P : SimpleGraph V} {H F : SimpleGraph W}
    {X S : Finset V} (e : V ↪ W) (π : W → V)
    (hleft : Function.LeftInverse π e) (hproj : ∀ ⦃x y⦄, H.Adj x y → G.Adj (π x) (π y))
    (hc : Completion H (liftDeleted e X) (S.map e) (P.map e) F) :
    Completion G X S P (F.comap e) := by
  have hf {x y : W} (h : F.Adj x y) : e (π x) = x := by
    obtain ⟨v,rfl⟩ := survivor_in_range e (hc.avoid h).1
    rw [hleft v]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y h
    have he : G.Adj (π (e x)) (π (e y)) := hproj (hc.allowed h)
    rwa [hleft x, hleft y] at he
  · intro x y h
    exact ⟨fun hm => (hc.avoid h).1 ((mem_liftDeleted e X x).mpr hm),
      fun hm => (hc.avoid h).2 ((mem_liftDeleted e X y).mpr hm)⟩
  · intro x y h hmem
    exact hc.external h ⟨(mem_liftSet e S x).mpr hmem.1,(mem_liftSet e S y).mpr hmem.2⟩
  · intro x hx
    have hh := hc.degree (e x) (mt (mem_liftDeleted e X x).mp hx)
    have hdeg : F.degree (e x) = (F.comap e).degree x :=
      Embedding.degree_eq_of_neighborSet_subset_range
        (f := SimpleGraph.Embedding.comap e F) (v := x)
        (fun y h => ⟨π y,hf (show F.Adj (e x) y from h).symm⟩)
    have hp := P.degree_map_apply e x
    simp only [← ncard_neighborSet] at hh hdeg hp ⊢
    rwa [hdeg,hp] at hh
  · intro x hx y hy
    let f : (F ⊔ P.map e) →g (F.comap e ⊔ P) := {
      toFun := π
      map_rel' := by
        rintro u v (h | h)
        · left
          change F.Adj (e (π u)) (e (π v))
          rw [hf h, hf h.symm]
          exact h
        · right
          obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj e P u v).mp h
          rw [hleft a, hleft b]
          exact hab
    }
    have h := (hc.connect (e x) (mt (mem_liftDeleted e X x).mp hx)
      (e y) (mt (mem_liftDeleted e X y).mp hy)).map f
    change (F.comap e ⊔ P).Reachable (π (e x)) (π (e y)) at h
    rwa [hleft x,hleft y] at h

def projectSide : V ⊕ V → V := Sum.elim id id

def pickSide (b : V → Bool) : V ↪ V ⊕ V where
  toFun v := if b v then .inl v else .inr v
  inj' := by
    intro x y h
    have he := congrArg projectSide h
    simpa [projectSide,apply_ite] using he

omit [Fintype V] [DecidableEq V] in
lemma project_pick (b : V → Bool) : Function.LeftInverse projectSide (pickSide b) := by
  intro x
  change projectSide (if b x then Sum.inl x else Sum.inr x) = x
  split <;> rfl

omit [Fintype V] [DecidableEq V] in
lemma project_double_edge (G : SimpleGraph V) :
    ∀ ⦃a b⦄, G.bipartiteDoubleCover.Adj a b → G.Adj (projectSide a) (projectSide b) := by
  rintro (a | a) (b | b) h <;> first | exact h | exact False.elim h

theorem Completion.project_double {G P : SimpleGraph V} {F : SimpleGraph (V ⊕ V)}
    {X S : Finset V} (b : V → Bool)
    (hc : Completion G.bipartiteDoubleCover (liftDeleted (pickSide b) X)
      (S.map (pickSide b)) (P.map (pickSide b)) F) :
    Completion G X S P (F.comap (pickSide b)) :=
  hc.project _ _ (project_pick b) (project_double_edge G)

end VTHam.Target
