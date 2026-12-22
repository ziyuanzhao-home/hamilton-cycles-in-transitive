import VTHam.Join.Price

/-!
# The two insertion matchings

The excess red degree is twice a common load plus one unit on the tips.
Balancing the directed columns divides the walks into two disjoint parts.
Each common unit occurs once in both parts. Each tip occurs in one part.
-/

noncomputable section

namespace VTHam.Join.Cancel

open Finset SimpleGraph
open VTHam.Layers.Paper
open scoped Classical

variable {V I K : Type*} {σ : V → ℝ} {T : Set V} {c : V → ℤ}
    {s : Finset I} {a b : I → V}

def load (c : V → ℤ) (T : Set V) (v : V) : ℤ := c v + mass T v
def double (c : V → ℤ) (T : Set V) (v : V) : ℤ := 2 * c v + mass T v

private lemma assign (σ : V → ℝ) (T : Set V) (c d : V → ℤ)
    (h : ∀ v, -1 ≤ 2*d v - signed σ (double c T) v ∧
      2*d v - signed σ (double c T) v ≤ 1) :
    ∃ A : Set V, A ⊆ T ∧ d = signed σ (load c A) := by
  let A := {v | v ∈ T ∧ d v ≠ signed σ c v}
  refine ⟨A,fun _ h => h.1,?_⟩
  funext v
  have hv := h v
  by_cases hs : σ v = 1 <;> by_cases ht : v ∈ T <;>
    simp only [A,Set.mem_ofPred_eq,signed,double,load,mass,hs,ht,ite_true,ite_false,
      true_and,false_and] at hv ⊢ <;> (try split_ifs) <;> omega

lemma split_flow (net : flow s a b = signed σ (double c T)) :
    ∃ (t : Finset I) (A : Set V), t ⊆ s ∧ A ⊆ T ∧
      flow t a b = signed σ (load c A) ∧
      flow (s \ t) a b = signed σ (load c (T \ A)) := by
  let d (i : I) (v : V) := pin (a i) v - pin (b i) v
  obtain ⟨p,hp⟩ := half s d (fun i _ => ⟨a i,b i,fun _ => rfl⟩)
  let t := s.filter fun i => p i = true
  have hts : t ⊆ s := filter_subset _ _
  have hdis (v : V) : -1 ≤ 2*flow t a b v - signed σ (double c T) v ∧
      2*flow t a b v - signed σ (double c T) v ≤ 1 := by
    rw [← net]
    simpa only [flow,t,sum_filter,d] using hp v
  obtain ⟨A,hA,h₁⟩ := assign σ T c _ hdis
  refine ⟨t,A,hts,hA,h₁,?_⟩
  have heq : flow (s \ t) a b = fun v => flow s a b v - flow t a b v := by
    funext v
    exact eq_sub_of_add_eq (sum_sdiff hts)
  rw [heq,net,h₁,← signed_sub]
  congr 1
  funext v
  by_cases h : v ∈ A
  · simp [double,load,mass,h,hA h]
    omega
  · simp [double,load,mass,h]
    omega

variable [Fintype V] [Fintype K] {J : K → SimpleGraph V} {m : K → ℕ}

/-- Dividing tips uses no extra multiplicity budget on either side. -/
theorem split_paid (net : flow s a b = signed σ (double c T))
    (hp : ∀ t ⊆ s, Paid (flow t a b) J m) :
    ∃ A : Set V, A ⊆ T ∧ Paid (signed σ (load c A)) J m ∧
      Paid (signed σ (load c (T \ A))) J m := by
  obtain ⟨t,A,ht,hA,h₁,h₂⟩ := split_flow net
  refine ⟨A,hA,?_,?_⟩
  · rw [← h₁]
    exact hp t ht
  · rw [← h₂]
    exact hp _ sdiff_subset

/-- The version with literal paper walks, allowing any number of parallel
red and blue edges. Deficits of two on U, one on the tips, zero elsewhere. -/
theorem split_walks [Fintype I] {G : SimpleGraph V} {U : Set V}
    (w : ∀ i, G.Walk (a i) (b i))
    (uses : ∀ u v, (∑ i, traversals (w i) u v) ≤
      ∑ j, if (J j).Adj u v then m j else 0)
    (net : flow univ a b = signed σ (double (mass U) T)) :
    ∃ A : Set V, A ⊆ T ∧ Paid (signed σ (load (mass U) A)) J m ∧
      Paid (signed σ (load (mass U) (T \ A))) J m :=
  split_paid net (fun t _ => paid_flow a b w uses t)

/-- Specified gate pairs are added only to the first channel. -/
theorem Paid.specified {n : K → ℕ} {A P : Set V}
    (h : Paid (signed σ (load c A)) J m)
    (g : Paid (signed σ (mass P)) J n) :
    Paid (signed σ (fun v => load c A v + mass P v)) J (fun j => m j + n j) := by
  rw [signed_add]
  exact h.add g

end VTHam.Join.Cancel
