import VTHam.Columns.Threads
import VTHam.Cuts.Count

/-!
Each link has two endpoints. A matching edge joining the endpoints
of the same link would give a fixed point of the step permutation.
Thus no overlap of the two simple graphs can lower a degree.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Columns
open Cuts Orbit Join

variable {V X P C : Type*} {A : Ports P X} {v : X → V}
  {J O : SimpleGraph V} {F : Turns X C} {w : C → Bool} {a k : ℕ}

namespace Marked
variable (M : Marked F w v O)

include M in
lemma on (inj : Function.Injective v) (i : X) :
    O.neighborSet (v i) = {v (F.F w i)} := by
  ext y
  constructor
  · intro h
    obtain ⟨j,e,rfl⟩ := M.only h
    obtain rfl := inj e
    exact rfl
  · rintro rfl
    exact M.edge i

include M in
lemma off {x} (hx : x ∉ Set.range v) : O.neighborSet x = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  intro y e
  obtain ⟨i,eq,_⟩ := M.only e
  exact hx ⟨i,eq.symm⟩

include M in
lemma degree (inj : Function.Injective v) (x) : (O.neighborSet x).ncard ≤ 1 := by
  by_cases he : x ∈ Set.range v
  · obtain ⟨i,rfl⟩ := he
    rw [M.on inj,Set.ncard_singleton]
  · rw [M.off he,Set.ncard_empty]
    decide

end Marked

namespace Threads
variable [Finite V] (p : Threads A v J) (M : Marked F w v O)
    (h : Long (F.system A) w a k) (hk : 1 ≤ k)

include p M h hk in
theorem apart {x y : V} (e : O.Adj x y) : ¬J.Adj x y := by
  intro f
  obtain ⟨i,rfl,rfl⟩ := M.only e
  rcases p.ends_connected f.reachable with eq|eq
  · exact F.free w i eq
  · apply h.period (A.mate i) 1 (by decide) hk
    change F.F w (A.mate (A.mate i)) = A.mate i
    rwa [A.mate_back]

include p M h hk in
theorem cycles : (J ⊔ O).IsCycles := by
  intro x hx
  have hy : x ∈ J.support := by rw [← p.covered M]; exact hx
  have dis : Disjoint (J.neighborSet x) (O.neighborSet x) :=
    Set.disjoint_left.mpr fun _ ha hb ↦ p.apart M h hk hb ha
  change (J.neighborSet x ∪ O.neighborSet x).ncard = 2
  rw [Set.ncard_union_eq dis]
  by_cases he : x ∈ Set.range v
  · obtain ⟨i,rfl⟩ := he
    rw [p.ends,M.on p.one,Set.ncard_singleton]
  · rw [p.internal x hy he,M.off he,Set.ncard_empty]

include p M h in
theorem count_ordinary : ∀ y ∈ (J ⊔ O).support, k ≤ (onCycle (J ⊔ O) O y).ncard := by
  apply (p.cells M).many_ordinary ((F.realize A w p.one).long h)
  intro x
  exact M.edge (A.mate x)

variable {D H : SimpleGraph V} {m : ℕ}

include p M h in
theorem sparse (cov : (F.realize A w p.one).track.Covered D.edgeSet m)
    (sm : 2*m ≤ k) (off : ∀ ⦃x y⦄, H.Adj x y → ¬J.Adj x y)
    {c : C} (gate : ¬F.ordinary c)
    (tag : ∀ x, H.Adj (v x) (v (F.F w x)) → F.label x = c) :
    SparseCuts ((J ⊔ O) \ D) H := by
  exact (p.cells M).once cov sm off ((F.realize A w p.one).once h gate
    (fun x e ↦ tag (A.mate x) e))

end Threads
end VTHam.Columns
