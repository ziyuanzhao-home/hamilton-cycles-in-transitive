/-
Adapted in part from Matija Bucić's Lean formalization of
Hamilton cycles in vertex-transitive graphs of large degree (Apache-2.0).
The project reorganizes the source and revises definitions, statements
and proofs. See THIRD_PARTY.md for the revision and the scope of reuse.
-/
import VTCommon.WalkCost
import VTCommon.LayerCosts

noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace VT73.Ten.Layers
open VT73.Orientation

variable {V : Type} {S : Finset V} {f : V → ℝ}

def restrict (S : Finset V) (f : V → ℝ) (x : ↥S) := f x.val
def pad (S : Finset V) (g : ↥S → ℝ) (x : V) := if h : x ∈ S then g ⟨x,h⟩ else 0

lemma pad_on (g : ↥S → ℝ) (x : ↥S) : pad S g x.val = g x := by simp [pad,x.property]

lemma pad_binary {g : ↥S → ℝ} (bin : Binary g) : Binary (pad S g) := by
  intro x
  by_cases h : x ∈ S
  · rw [show pad S g x = g ⟨x,h⟩ from pad_on g ⟨x,h⟩]
    exact bin _
  exact Or.inl (dif_neg h)

variable [Fintype V] {R : Weight V} {σ : V → ℝ}

def arcs (R : Weight V) (S : Finset V) (σ : V → ℝ) :=
  (S ×ˢ S).filter fun e => σ e.1 = 1 ∧ 0 < R.w e.1 e.2

lemma arc_data (i : ↥(arcs R S σ)) :
    (i.val.1 ∈ S ∧ i.val.2 ∈ S) ∧ σ i.val.1 = 1 ∧ 0 < R.w i.val.1 i.val.2 := by
  simpa only [arcs,mem_filter,mem_product] using i.property

def ori (R : Weight V) (S : Finset V) (σ : V → ℝ) : Orientation ↥S ↥(arcs R S σ) where
  tail i := ⟨i.val.1,(arc_data i).1.1⟩
  head i := ⟨i.val.2,(arc_data i).1.2⟩

def raw (R : Weight V) (S : Finset V) (σ : V → ℝ) (i : ↥(arcs R S σ)) :=
  R.w i.val.1 i.val.2

lemma arc_pos (i : ↥(arcs R S σ)) : 0 < raw R S σ i := (arc_data i).2.2

lemma arc_shores (s : Sides R σ) (S : Finset V) :
    (ori R S σ).Shores (fun x => σ x.val) := by
  refine ⟨fun u => s.sign u.val, fun i => (arc_data i).2.1, fun i => ?_⟩
  have a := (arc_data i).2
  exact (s.opposite _ _ (by rw [R.symm]; exact a.2 : 0 < R.w i.val.2 i.val.1)).trans (congrArg Neg.neg a.1)

lemma twice_arcs (s : Sides R σ) (S : Finset V) (z : V → V → ℝ)
    (sym : ∀ x y, z x y = z y x) :
    2*(∑ i : ↥(arcs R S σ), raw R S σ i * z i.val.1 i.val.2) =
      ∑ x ∈ S, ∑ y ∈ S, R.w x y * z x y := by
  let val (x y : V) := if σ x = 1 ∧ 0 < R.w x y then R.w x y * z x y else 0
  have recount : (∑ i : ↥(arcs R S σ), raw R S σ i * z i.val.1 i.val.2) =
      ∑ x ∈ S, ∑ y ∈ S, val x y := by
    have he := sum_attach (arcs R S σ) (fun e : V × V => R.w e.1 e.2 * z e.1 e.2)
    rw [arcs,sum_filter,sum_product] at he
    exact he
  have symmetry (x y) : val x y + val y x = R.w x y * z x y := by
    dsimp [val]
    rw [R.symm y x,sym y x]
    rcases (R.nn x y).eq_or_lt with e|e
    · simp [← e]
    have swap := s.opposite _ _ e
    rcases s.sign y with h|h <;> norm_num [e,h,swap]
  rw [recount, two_mul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib,symmetry]

/-- The mass identity follows by testing on the two ends of one edge.
Using an indicator avoids a separate incidence count for each shore. -/
lemma arc_mass (s : Sides R σ) (S : Finset V) (x : ↥S) :
    (ori R S σ).mass (raw R S σ) x = R.mass x.val S := by
  let d (u : V) : ℝ := if u = x.val then 1 else 0
  have h := twice_arcs s S (fun u v => d u + d v) (fun _ _ => add_comm ..)
  have eq (u : ↥S) : @ite ℝ (u = x) (Classical.propDecidable _) 1 0 = d u.val := by
    by_cases yes : u = x
    · subst u; simp [d]
    simp [yes,d,Subtype.val_inj]
  have part (u : V) : ∑ v ∈ S, R.w u v * d v = R.w u x.val := by
    simp [d,mul_ite,x.property]
  have col : (∑ u ∈ S, R.w u x.val) = R.mass x.val S :=
    sum_congr rfl fun u _ => R.symm _ _
  have left : (∑ u ∈ S, ∑ v ∈ S, R.w u v * d u) = R.mass x.val S := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl (fun v _ => ?_)) col
    rw [←part v]
    exact sum_congr rfl fun u _ => by rw [R.symm u v]
  have right : (∑ u ∈ S, ∑ v ∈ S, R.w u v * d v) = R.mass x.val S := by
    simp only [part]; exact col
  have double : (∑ u ∈ S, ∑ v ∈ S, R.w u v * (d u+d v)) = 2*R.mass x.val S := by
    simp only [mul_add,sum_add_distrib,left,right,two_mul]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  refine Eq.trans ?_ (h.trans double)
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg (fun n => raw R S σ i * n) (congrArg₂ (· + ·) (eq ((ori R S σ).tail i)) (eq ((ori R S σ).head i)))

theorem arc_energy (s : Sides R σ) (S : Finset V) (hf : Binary f) :
    2*(ori R S σ).energy (raw R S σ) (restrict S f) = cut R (both S) f := by
  rw [inside]
  have h := twice_arcs s S (gap f) (gap_swap f)
  simpa only [Orientation.energy,Orientation.grad,ori,restrict,binary_sq hf] using h

lemma other_shore {G : SimpleGraph V} (h : shore G S) : shore G Sᶜ := by
  intro u v e
  simpa only [mem_compl] using not_congr (h u v e)

lemma equal_shores {G : SimpleGraph V} (h : shore G S)
    (supp : VT73.Metric.OnGraph G R) : S.card = Sᶜ.card := by
  have avg : R.avg (sel S) = sel Sᶜ := by
    funext u
    have term (v) : R.w u v * sel S v = R.w u v * sel Sᶜ u := by
      by_cases e : G.Adj u v
      · simp only [sel,mem_compl,h v u e.symm]
      · rw [supp _ _ e,zero_mul,zero_mul]
    simp only [Weight.avg,term,← sum_mul,R.stochastic,one_mul]
  have sums (A : Finset V) : (∑ y, sel A y) = (A.card:ℝ) := by
    simpa using sum_sel A (fun _ => 1)
  have htotal := R.avg_total (sel S)
  rw [avg,sums,sums] at htotal
  exact_mod_cast htotal.symm

lemma edge_zero (G : SimpleGraph V) (x : V) :
    edgeCost G (sel (univ.filter (G.Reachable x))) = 0 := by
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  split
  · next e =>
    have eq : G.Reachable x a ↔ G.Reachable x b :=
      ⟨fun p => p.trans e.reachable,fun q => q.trans e.symm.reachable⟩
    simp [gap,sel,eq]
  · rfl

lemma point_sum (M : V → V → ℝ) (symm : ∀ u v, M u v = M v u)
    (diag : ∀ u, M u u = 0) (x : V) :
    ∑ u, ∑ v, M u v * gap (sel {x}) u v = 2 * ∑ v, M x v := by
  have eq (u v) : M u v * gap (sel {x}) u v =
      (if u = x then M x v else 0) + (if v = x then M x u else 0) := by
    by_cases a : u = x <;> by_cases b : v = x <;> simp [a,b,diag,gap,sel,symm u x]
  simp only [eq,sum_add_distrib]
  rw [sum_comm (f := fun u v => if u = x then M x v else 0)]
  simp [two_mul]

lemma point_cost (G : SimpleGraph V) (x : V) :
    edgeCost G (sel {x}) = 2*((G.neighborSet x).ncard:ℝ) := by
  let M (u v) : ℝ := if G.Adj u v then 1 else 0
  have row : (∑ v, M x v) = ((G.neighborSet x).ncard:ℝ) := by
    have eq : (↑(univ.filter (G.Adj x)) : Set V) = G.neighborSet x := by ext; simp
    rw [← eq,Set.ncard_coe_finset]
    simp [M,←sum_filter]
  rw [← row, ← point_sum M (fun u v => by simp only [M, show G.Adj u v ↔ G.Adj v u from ⟨Adj.symm,Adj.symm⟩])
    (fun u => by simp [M])]
  simp only [M,ite_mul,one_mul,zero_mul,edgeCost]

end VT73.Ten.Layers
