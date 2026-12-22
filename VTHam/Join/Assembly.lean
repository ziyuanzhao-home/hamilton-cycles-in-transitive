import VTHam.Join.Family
import VTHam.Join.Cuts
import VTHam.Join.Choice

/-!
# Selection and opening together

Use one option for each ordinary matching edge of the second table. Its
endpoint below is an endpoint of the B pair reached from a free end, so
the options do not need a second independent indexing by B pairs.
-/

noncomputable section

namespace VTHam.Join

open SimpleGraph
open scoped Classical

variable {V K I E : Type*} {A B C : SimpleGraph V} {H L : K → SimpleGraph V}

structure Options (B : SimpleGraph V) (H : K → SimpleGraph V) (I E : Type*) where
  owner : E → I
  gate : E → K
  endpoint : E → V
  distinct : Function.Injective endpoint
  contact : ∀ e, ∃ y, B.Adj (endpoint e) y ∧ (H (gate e)).Adj (endpoint e) y
  localList : ∀ v ∈ B.support, ∃ i, ∀ e, owner e = i → B.Reachable v (endpoint e)

def Options.selected (o : Options B H I E) (f : I → E) : Set K := Set.range (o.gate ∘ f)

lemma Options.hit (o : Options B H I E) {f : I → E} (hf : ∀ i, o.owner (f i) = i) :
    Hit B (bundle H (o.selected f)) := by
  intro v hv
  obtain ⟨i,hi⟩ := o.localList v hv
  obtain ⟨y,he,hgate⟩ := o.contact (f i)
  exact ⟨o.endpoint (f i),y,hi _ (hf i),he,o.gate (f i),⟨i,rfl⟩,hgate⟩

variable [Fintype V] [Finite K] [Finite I] [Finite E]

omit [Finite K] [Finite I] [Finite E] in
lemma Options.option_bound (o : Options B H I E) (a : K) :
    {e | o.gate e = a}.ncard ≤ (H a).support.ncard := by
  refine Set.ncard_le_ncard_of_injOn o.endpoint ?_ o.distinct.injOn
  intro e he
  obtain ⟨_,_,h⟩ := o.contact e
  rw [← (show o.gate e = a from he)]
  exact h.left_mem_support

lemma Options.select (o : Options B H I E) (hfamily : GateFamily A B H L)
    {q k : ℕ} (hk : 2*q^2 + 2 < k)
    (large : ∀ i, k^2 ≤ {e | o.owner e = i}.ncard)
    (small : ∀ a, (H a).support.ncard ≤ q)
    (short : ∀ p, {a | visits A H a p}.ncard ≤ k) :
    ∃ f : I → E, (∀ i, o.owner (f i) = i) ∧ Function.Injective (o.gate ∘ f) ∧
      SparseCuts A (bundle H (o.selected f)) ∧ Hit B (bundle H (o.selected f)) := by
  obtain ⟨f,hf,hinj,huniq⟩ :=
    choose_gates o.owner o.gate (visits A H) hk large
      (fun a => (o.option_bound a).trans (small a))
      (fun a => (visits_bound A H a).trans (small a)) short
  refine ⟨f,hf,hinj,bundle_sparse hfamily.once ?_,o.hit hf⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ p hi hj
  exact congrArg (o.gate ∘ f) (huniq i j p hi hj)

/-- The conditions on the original cycles and the individual gates yield a
simultaneous selection preserving all degrees and routing every vertex to
an ordinary cut. -/
theorem open_gates [DecidableEq V] (o : Options B H I E) (hc : A.IsCycles)
    (hit : Hit A C) (hfamily : GateFamily (A \ C) B H L)
    {q k : ℕ} (hk : 2*q^2 + 2 < k)
    (large : ∀ i, k^2 ≤ {e | o.owner e = i}.ncard)
    (small : ∀ a, (H a).support.ncard ≤ q)
    (short : ∀ p, {a | visits (A \ C) H a p}.ncard ≤ k) :
    ∃ f : I → E, (∀ i, o.owner (f i) = i) ∧ Function.Injective (o.gate ∘ f) ∧
      let U := o.selected f
      let T := opened (A \ C) B (bundle H U) (bundle L U)
      Rooted T (A.support ∪ B.support) C.support ∧
      ∀ v, T.degree v = ((A \ C) ⊔ B).degree v := by
  obtain ⟨f,hf,hinj,hs,hh⟩ := o.select hfamily hk large small short
  exact ⟨f,hf,hinj,
    rooted_opened_of_cycles hc hit hs hh (hfamily.intoFirst (o.selected f)),
    by simpa only [← ncard_neighborSet] using hfamily.opened_degree (o.selected f)⟩

end VTHam.Join
