import VTHam.Front.Arrows
import VTHam.Columns.Loom
import VTHam.Exits.Complete

/-!
Read the ordinary rows and gates on the two actual tables.
The default edges of a gate occur either in the first matching
or in an extension in the second table.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Front
open Columns Exits GateRows

variable {V I R L N : Type} [Fintype V] [DecidableEq V]
    {M k q c₁ c₂ : ℕ} {G K T : SimpleGraph V} {S : Finset V}
    {P Q : PackRows V I M} {O : OrdinaryRows G P} {Y Z : Set V}
    (F : GateRows O Q) (A : PackRows V R M) (h : Disjoint A.area Q.area)

abbrev First (L : Type) (G K : SimpleGraph V) (Y : Set V) (c k : ℕ) :=
  Weave L (F.first A h).turns Subtype.val G K Y c k

abbrev Second (P : PackRows V I M) (N : Type) (G T : SimpleGraph V) (Z : Set V) (c k : ℕ) :=
  Weave N P.movable.turns Subtype.val G T Z c k

variable (a : First F A h L G K Y c₁ k) (b : Second P N G T Z c₂ k)

def firstCircuit := a.circuit ((F.first A h).marked a.w)
def secondCircuit := b.circuit (P.movable.marked b.w)

lemma first_cover : (firstCircuit F A h a).graph.support = Y :=
  a.coverage ((F.first A h).marked a.w)

lemma second_cover : (secondCircuit b).graph.support = Z :=
  b.coverage (P.movable.marked b.w)

lemma first_pairs : F.aPairs ≤ (firstCircuit F A h a).O := by
  change F.aPairs ≤ (F.first A h).graph a.w
  rw [F.graph_first]
  exact le_sup_right

lemma gate_support (Q : PackRows V I M) (i : Q.Name) :
    (Q.ringAt i).graph.support = Q.points i := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,e⟩
    exact (Q.ringAt i).edge_mem e
  · rw [← Q.old_support i]
    exact support_mono (show Q.old i ≤ (Q.ringAt i).graph from le_sup_left)

def doors (apart : Disjoint Y Z)
    (ext : F.extensions ≤ T) (inc : ∀ i, Q.Γ i ≤ G)
    (clear : Disjoint Q.area (↑S : Set V))
    (small : 2 * (Nat.log 2 M + 2) ≤ q) :
    Doors G S (firstCircuit F A h a) (secondCircuit b)
      (fun i ↦ (Q.ringAt i).graph) Q.old O.free q := by
  have dis : Disjoint (firstCircuit F A h a).graph.support (secondCircuit b).graph.support := by
    rwa [first_cover, second_cover]
  have be : F.extensions ≤ (secondCircuit b).graph :=
    ext.trans (le_sup_right.trans le_sup_left)
  refine ⟨?_,?_,?_,?_,fun _ ↦ le_sup_left,?_,F.used (first_pairs F A h a)
    (F.traversed.trans be),?_,?_,F.routes be,O.free_end b.w,?_⟩
  · intro i x hx
    exact (Q.ringAt i).degree ((Q.ringAt i).edge_mem hx.choose_spec)
  · intro i
    exact (Q.ringAt i).graph_le.trans (inc _)
  · intro i
    rw [gate_support]
    exact clear.mono_left ((Q.cover i).trans Q.included)
  · intro i j ne
    rw [gate_support,gate_support]
    exact Q.separate ne
  · intro i x hx
    rw [gate_support] at hx
    change x ∈ (Q.ringAt i).points at hx
    rw [PackRows.old, Ring.old_degree, ite_eq_left hx]
  · intro i
    exact ⟨Sum.inr i,fun hn ↦ hn,fun x e ↦ F.gate_edge_label A h a.w x e⟩
  · intro i x y e ne
    have alt : (Q.new i).Adj x y := Or.resolve_left e ne
    exact F.isolated dis ((first_pairs F A h a).trans (firstCircuit F A h a).marked_le) i alt
  · intro i
    rw [gate_support]
    exact (Q.short i).trans small

end VTHam.Front
