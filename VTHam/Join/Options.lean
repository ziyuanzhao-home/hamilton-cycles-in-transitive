import VTHam.Join.Assembly

/-! # Obtaining the lists from ordinary matching edges of B -/

noncomputable section

namespace VTHam.Join

open SimpleGraph
open scoped Classical

variable {V K : Type*} {B O : SimpleGraph V} {H : K → SimpleGraph V}
    {free : Set V}

/-- The nontrivial components of a table. Unused vertices, including
vertices in the other table, contribute no index. -/
abbrev Active (B : SimpleGraph V) :=
  Set.range fun v : B.support => B.connectedComponentMk v.val

/-- Ordinary edges on the component of v, as unordered pairs. -/
def onCycle (B O : SimpleGraph V) (v : V) : Set O.edgeSet :=
  {e | ∃ x y, e.val = s(x,y) ∧ B.Reachable v x}

/-- A free point has an attached path to a B pair inside its own component.
Distinct free points have distinct entry points to their pairs. -/
structure FreeRoutes (B : SimpleGraph V) (H : K → SimpleGraph V) (free : Set V) where
  dest : free → V
  gate : free → K
  disjoint : Function.Injective dest
  along : ∀ x, B.Reachable x.val (dest x)
  contact : ∀ x, ∃ y, B.Adj (dest x) y ∧ (H (gate x)).Adj (dest x) y

private lemma orient_edge (hf : ∀ ⦃x y⦄, O.Adj x y → x ∈ free ∨ y ∈ free)
    (e : O.edgeSet) : ∃ (x : free) (y : V), O.Adj x.val y ∧ e.val = s(x.val,y) := by
  obtain ⟨e,he⟩ := e
  induction e with
  | h a b =>
    have h := O.mem_edgeSet.mp he
    rcases hf h with ha | hb
    · exact ⟨⟨a,ha⟩,b,h,rfl⟩
    · exact ⟨⟨b,hb⟩,a,h.symm,Sym2.eq_swap⟩

/-- Choosing just one free end of each ordinary edge suffices. The size
count uses unordered edges, so there is no factor of two from directions. -/
theorem ordinary_options (routes : FreeRoutes B H free)
    (hsub : O ≤ B) (hm : ∀ v, (O.neighborSet v).ncard ≤ 1)
    (hf : ∀ ⦃x y⦄, O.Adj x y → x ∈ free ∨ y ∈ free)
    {m : ℕ} (hlarge : ∀ v ∈ B.support, m ≤ (onCycle B O v).ncard)
    [Finite V] :
    ∃ o : Options B H (Active B) O.edgeSet, ∀ i, m ≤ {e | o.owner e = i}.ncard := by
  choose x y hx eq using orient_edge hf
  have hinj : Function.Injective x := by
    intro a b hab
    have h' : (x a).val = (x b).val := congrArg Subtype.val hab
    have hb : O.Adj (x a).val (y b) := h'.symm ▸ hx b
    have hy : y a = y b := Set.ncard_le_one_iff_subsingleton.mp (hm _) (hx a) hb
    apply Subtype.ext
    rw [eq a,eq b,h',hy]
  let owner (e : O.edgeSet) : Active B :=
    ⟨B.connectedComponentMk (x e).val, ⟨⟨_,(hsub (hx e)).left_mem_support⟩,rfl⟩⟩
  have localList : ∀ v ∈ B.support, ∃ i, ∀ e, owner e = i → B.Reachable v (routes.dest (x e)) := by
    intro v hv
    let i : Active B := ⟨B.connectedComponentMk v,⟨⟨v,hv⟩,rfl⟩⟩
    refine ⟨i,fun e he => ?_⟩
    have hvx : B.Reachable v (x e).val := ConnectedComponent.exact (congrArg Subtype.val he.symm)
    exact hvx.trans (routes.along _)
  let o : Options B H (Active B) O.edgeSet := {
    owner := owner
    gate := routes.gate ∘ x
    endpoint := routes.dest ∘ x
    distinct := routes.disjoint.comp hinj
    contact := fun e => routes.contact (x e)
    localList := localList
  }
  refine ⟨o,?_⟩
  rintro ⟨_,⟨⟨v,hv⟩,rfl⟩⟩
  refine (hlarge v hv).trans (Set.ncard_le_ncard ?_)
  rintro e ⟨a,b,he,hva⟩
  have hreach : B.Reachable v (x e).val := by
    rcases Sym2.eq_iff.mp ((eq e).symm.trans he) with h | h
    · rw [h.1]
      exact hva
    · have hy : B.Reachable v (y e) := h.2.symm ▸ hva
      exact hy.trans (hsub (hx e)).symm.reachable
  exact Subtype.ext (ConnectedComponent.sound hreach.symm)

end VTHam.Join
