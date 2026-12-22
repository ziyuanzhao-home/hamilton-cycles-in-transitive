import VTHam.Join.Cancellation

/-!
# The insertion-step degree calculation

There are ten labelled simple graphs. A repeated reference matching
occurs twice. Family A uses empty graphs for the gate reference, the
extensions and the held gate pairs. Their contribution in family B
accounts for both vertices of every gate pair left to family A.
-/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph
open scoped Classical

variable {V K : Type*} {U T P : Set V} {σ : V → ℝ} {J : K → SimpleGraph V}

structure Stage (V : Type*) where
  y : SimpleGraph V
  ordinary : SimpleGraph V
  gate : SimpleGraph V
  attach : SimpleGraph V
  old : SimpleGraph V
  extend : SimpleGraph V
  held : SimpleGraph V

abbrev Part := Unit ⊕ Bool ⊕ Bool
abbrev Label := Bool × Part

def Stage.graph (w : Stage V) (i : Label) : SimpleGraph V :=
  if i.1 then Sum.elim (fun _ => w.y)
    (Sum.elim (fun _ => w.ordinary) (fun _ => w.gate)) i.2
  else Sum.elim (fun _ => w.attach)
    (Sum.elim (fun b => if b then w.old else w.extend) (fun _ => w.held)) i.2

/-- This is the degree profile of the original path systems. Each
incidence is local. No assignment to the two matchings has been made. -/
structure Placement (w : Stage V) (U T : Set V) where
  source : Set V
  inside : Set V
  hit : Set V
  localTip : Set V
  extended : Set V
  further : Set V
  remoteTip : Set V
  fixed : Set V
  unusedO : Set V
  unusedG : Set V
  refY : ∀ v, valency w.y v = mass source v
  refO : ∀ v, valency w.ordinary v =
    mass inside v + mass hit v + mass localTip v + mass extended v + mass unusedO v
  refG : ∀ v, valency w.gate v =
    mass further v + mass remoteTip v + mass fixed v + mass unusedG v
  first : ∀ v, valency w.attach v = mass source v + 2 * mass inside v + mass hit v
  cycle : ∀ v, valency w.old v = mass hit v + mass localTip v + mass extended v
  second : ∀ v, valency w.extend v = mass extended v + 2 * mass further v + mass remoteTip v
  held : ∀ v, valency w.held v = mass fixed v
  tips : ∀ v, mass T v = mass localTip v + mass remoteTip v
  unused : ∀ v, mass U v = mass unusedO v + mass unusedG v

variable {w : Stage V}

lemma Placement.degree (p : Placement w U T) :
    difference w.graph Prod.fst = double (mass U) T := by
  funext v
  simp only [difference,Fintype.sum_prod_type,Fintype.sum_bool,Part,Fintype.sum_sum_type,
    Fintype.sum_unique,twist,Stage.graph,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,
    ite_true,ite_false,double,p.refY,p.refO,p.refG,p.first,p.cycle,p.second,p.held,p.tips,p.unused]
  omega

lemma Stage.below (w : Stage V) {H : SimpleGraph V}
    (y : w.y ≤ H) (o : w.ordinary ≤ H) (g : w.gate ≤ H) (a : w.attach ≤ H)
    (c : w.old ≤ H) (e : w.extend ≤ H) (f : w.held ≤ H) :
    ∀ i, w.graph i ≤ H := by
  rintro ⟨b,(_ | (x | _))⟩ <;> cases b <;> (try cases x) <;>
    first | exact y | exact o | exact g | exact a | exact c | exact e | exact f

variable [Fintype V] [Fintype K]

theorem Placement.divide (p : Placement w U T) (cross : Cross σ (⨆ j, J j))
    (cover : ∀ i, w.graph i ≤ ⨆ j, J j) :
    ∃ A : Set V, A ⊆ T ∧
      Paid (signed σ (load (mass U) A)) J (fun _ => 10) ∧
      Paid (signed σ (load (mass U) (T \ A))) J (fun _ => 10) := by
  have h (i : Label) : Cross σ (w.graph i) := fun _ _ e => cross (cover i e)
  have hp := Cancel.divide h (uses_uniform cover) p.degree
  have hc : Fintype.card Label = 10 := by simp [Label,Part]
  rw [hc] at hp
  exact hp

/-- A separate supplied matching on P can be charged to the first
insertion. In family B take the empty matching and P empty. -/
theorem Placement.with_pairs (p : Placement w U T) (cross : Cross σ (⨆ j, J j))
    (cover : ∀ i, w.graph i ≤ ⨆ j, J j)
    {Q : SimpleGraph V} (hq : Q ≤ ⨆ j, J j) (hP : valency Q = mass P) :
    ∃ A : Set V, A ⊆ T ∧
      Paid (signed σ (fun v => load (mass U) A v + mass P v)) J (fun _ => 11) ∧
      Paid (signed σ (load (mass U) (T \ A))) J (fun _ => 10) := by
  obtain ⟨A,hA,h₁,h₂⟩ := p.divide cross cover
  have hQ := paid_one (J := J) (σ := σ) (fun _ _ e => cross (hq e)) hq
  rw [hP] at hQ
  exact ⟨A,hA,h₁.specified hQ,h₂⟩

end VTHam.Join.Cancel
