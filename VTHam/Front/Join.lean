import VTHam.Front.Allowed
import VTHam.Front.Census

/-!
The last application of the joining argument, after the second
table has absorbed the released vertices and all prescribed edges.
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

variable (a : First F A h L G K Y c₁ k) (b : Second P N G T Z c₂ k)

variable [Finite I] {t : ℕ} {R' H M₀ : SimpleGraph V} {X : Finset V}
    {Z₀ E Y₀ : Set V} {trees : Fifteen G Z₀ E t}

def joinTables (d : Opened (firstCircuit F A h a) H R' trees)
    (partition : Census (firstCircuit F A h a) Y₀ (Z₀ ∪ E) X S)
    (area : Z = Y₀ ∪ d.rest) (ext : F.extensions ≤ T)
    (small : 2*(Nat.log 2 M + 2) ≤ q) (space : 2*q^2+2 < k)
    (incA : ∀ i, A.Γ i ≤ G) (incP : ∀ i, P.Γ i ≤ G) (incQ : ∀ i, Q.Γ i ≤ G)
    (clearP : Disjoint P.area (↑S : Set V)) (clearQ : Disjoint Q.area (↑S : Set V))
    (sub : K ≤ G) (sub' : T ≤ G ⊔ M₀) (away : Disjoint b.H.support (↑S : Set V))
    (fixed : ∀ x ∈ S, ∀ y ∈ S, T.Adj x y ↔ M₀.Adj x y) :
    Join.Witness G X S M₀ := by
  have sep : Disjoint Y Z := by
    rw [← first_cover F A h a, area]
    exact partition.disjoint.mono_right
      (Set.union_subset_union (Set.Subset.refl _) Set.inter_subset_left)
  exact d.witness partition ((second_cover b).trans area)
    (true_first F A h a sub incA incQ) (true_second b sub' incP)
    (induced_second b fixed away clearP) (doors F A h a b sep ext incQ clearQ small) space

variable {U₁ U₂ : Set V} {m : ℕ} {side : V → Bool}

theorem openFirst (ne : A.covered.Nonempty) (incA : ∀ i, A.Γ i ≤ G)
    (flip : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y)
    (ref : References R' A.area U₁ U₂ side) (banks : Cuts.Banks G H U₁ U₂ m)
    (trees : Fifteen G (U₁ ∪ U₂) E t) (rs : R' ≤ G) (ht : 0 < t)
    (off : Disjoint (U₁ ∪ U₂) E) (out : Disjoint Y E)
    (scale : 6*(9*m^2*c₁) ≤ k) :
    Nonempty (Opened (firstCircuit F A h a) H R' trees) := by
  refine open_first (eligible F A h a incA flip) (nonempty F A h a ne)
    ref banks trees rs ht off ?_ ?_
  · rwa [first_cover]
  · change 6*(9*m^2*a.port.cap) ≤ k
    rwa [a.eq]

#print axioms joinTables
#print axioms openFirst

end VTHam.Front
