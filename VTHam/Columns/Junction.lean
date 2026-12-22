import VTHam.Columns.Segments
import VTHam.Columns.Turns

/-!
The fixed part of the table, before any straight matching is chosen.
Each port carries the rank at which we would enter its straight run.
Ranks at the two ends of a run sum to cap minus one.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Columns

variable {V X P C : Type*}

def Hop (L : SimpleGraph V) (a b : V) : Prop :=
  ∃ q : L.Walk a b, q.length ≤ 3

structure OrderData (P : Type*) where
  rank : P → ℕ
  cap : ℕ
  bound : ∀ p, rank p < cap

/-- v gives the points on the short cycles, p the two boundaries
of all straight runs. K is the actual graph of the connections, B
its vertex set, L the compressed graph of allowed fixed steps. -/
structure Junction (D : OrderData P) (F : Turns X C) (v : X → V) (p : P → V)
    (K L : SimpleGraph V) (B : Set V) where
  enter : X → P
  turn : P → X ⊕ P
  start : ∀ x, turn (enter x) = .inl x
  terminal : ∀ {i x}, turn i = .inl x → enter x = i
  across : ∀ {i j}, turn i = .inr j → turn j = .inr i
  different : ∀ {i j}, turn i = .inr j → i ≠ j
  rise : ∀ {i j}, turn i = .inr j → D.cap ≤ D.rank i + D.rank j
  gate : ∀ w x, ¬ F.ordinary (F.label x) →
    D.cap ≤ D.rank (enter x) + D.rank (enter (F.F w x))
  fixed : Segments K B (Set.range p ∪ Set.range v)
  to_port : ∀ x, K.Reachable (v x) (p (enter x))
  continueAt : ∀ i j, turn i = .inr j → K.Reachable (p i) (p j)
  terminal_short : ∀ x, Hop L (v x) (p (enter x))
  cross_short : ∀ i j, turn i = .inr j → Hop L (p i) (p j)

/-- Convenience convention for N straight runs, indexed by 0,...,N-1.
False means a left port. -/
def railRank (N i : ℕ) (right : Bool) : ℕ := if right then N-1-i else N+i

lemma railRanks {N i : ℕ} (hi : i < N) :
    railRank N i false + railRank N i true + 1 = 2*N := by
  simp only [railRank, Bool.false_eq_true, ↓reduceIte]
  omega

end VTHam.Columns
