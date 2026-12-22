import VTHam.Cuts.Windows
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
Translating a choice of ordinary matching edges into a simple graph
with the roots as its precise support.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Cuts
variable {V I E : Type*} {O G : SimpleGraph V} {f : I → E}

structure Orient (O : SimpleGraph V) (E : Type*) where
  x : E → V
  y : E → V
  left : Function.Injective x
  right : Function.Injective y
  cross : ∀ e g, x e ≠ y g
  has : ∀ e, O.Adj (x e) (y e)

namespace Orient
variable (R : Orient O E)

def key (e : E) := s(R.x e,R.y e)

def root (f : I → E) : I ⊕ I → V := Sum.elim (R.x ∘ f) (R.y ∘ f)

def cut (f : I → E) : SimpleGraph V where
  Adj v w := ∃ i, s(v,w) = R.key (f i)
  symm := ⟨fun _ _ ⟨i,e⟩ ↦ ⟨i,Sym2.eq_swap.trans e⟩⟩
  loopless := by
    constructor
    rintro v ⟨i,e⟩
    rcases Sym2.eq_iff.mp e with h|h
    · exact R.cross _ _ (h.1.symm.trans h.2)
    · exact R.cross _ _ (h.2.symm.trans h.1)

theorem edgeSet (f : I → E) : (R.cut f).edgeSet = Set.range (R.key ∘ f) := by
  ext e
  induction e with
  | h v w =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i,h.symm⟩
    · rintro ⟨i,h⟩
      exact ⟨i,h.symm⟩

theorem sub (f : I → E) : R.cut f ≤ O := by
  rintro v w ⟨i,he⟩
  rw [← SimpleGraph.mem_edgeSet, he]
  exact R.has _

theorem support (f : I → E) : (R.cut f).support = Set.range (R.root f) := by
  ext v
  rw [SimpleGraph.mem_support]
  constructor
  · rintro ⟨w,i,e⟩
    rcases Sym2.eq_iff.mp e with h|h
    · exact ⟨.inl i,h.1.symm⟩
    · exact ⟨.inr i,h.1.symm⟩
  · rintro ⟨(i|i),rfl⟩
    · exact ⟨R.y (f i),i,rfl⟩
    · exact ⟨R.x (f i),i,Sym2.eq_swap⟩

theorem root_inj (inj : Function.Injective f) : Function.Injective (R.root f) := by
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (inj (R.left eq))
  · exact (R.cross _ _ eq).elim
  · exact (R.cross _ _ eq.symm).elim
  · exact congrArg Sum.inr (inj (R.right eq))

theorem matching [Finite V] (f : I → E) (v : V) : ((R.cut f).neighborSet v).ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff_subsingleton]
  rintro a ⟨i,h⟩ b ⟨j,g⟩
  rcases Sym2.eq_iff.mp h with hi|hi <;> rcases Sym2.eq_iff.mp g with hj|hj
  · exact hi.2.trans ((congrArg R.y (R.left (hi.1.symm.trans hj.1))).trans hj.2.symm)
  · exact (R.cross _ _ (hi.1.symm.trans hj.1)).elim
  · exact (R.cross _ _ (hj.1.symm.trans hi.1)).elim
  · exact hi.2.trans ((congrArg R.x (R.right (hi.1.symm.trans hj.1))).trans hj.2.symm)

end Orient
end VTHam.Cuts
