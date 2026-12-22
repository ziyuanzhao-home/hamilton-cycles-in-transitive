import VTHam.Join.Links
import VTHam.Join.Insertion

/-! # Realizing the two matching channels of a single insertion -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Target
open VTHam.Layers.Hall
open scoped Classical

variable {V : Type*} {U D I T P A : Set V} {G F H Q : SimpleGraph V}

/-- U and D are the two unions of opposite half-columns. The two
channels overlap only at the vertices to be used twice. -/
structure Site (U D I T P : Set V) : Prop where
  channels : Disjoint U D
  columns : Disjoint (U ∪ D) (I ∪ T ∪ P)
  tips : Disjoint T I
  pairs : Disjoint P (I ∪ T)

lemma Site.outer (h : Site U D I T P) {x : V} (hx : x ∈ U ∪ D) :
    x ∉ I ∧ x ∉ T ∧ x ∉ P := by
  have hn := Set.disjoint_left.mp h.columns hx
  exact ⟨fun hm => hn (.inl (.inl hm)),fun hm => hn (.inl (.inr hm)),fun hm => hn (.inr hm)⟩

lemma Site.apart (h : Site U D I T P) : Disjoint (U ∪ D ∪ T) (I ∪ P) := by
  refine Set.disjoint_left.mpr ?_
  rintro x (hx|hx) (hi|hi)
  · exact (h.outer hx).1 hi
  · exact (h.outer hx).2.2 hi
  · exact Set.disjoint_left.mp h.tips hx hi
  · exact Set.disjoint_left.mp h.pairs hi (.inr hx)

lemma Site.offFirst (h : Site U D I T P) (sub : A ⊆ T) (i : (I ⊕ A) ⊕ P) :
    withPairs I A P i ∉ U := by
  intro hx
  have hn := h.outer (Or.inl hx)
  rcases i with ((x|x)|x)
  · exact hn.1 x.property
  · exact hn.2.1 (sub x.property)
  · exact hn.2.2 x.property

lemma Site.offSecond (h : Site U D I T P) (A : Set V) (i : I ⊕ (T \ A : Set V)) :
    channel I (T \ A) i ∉ D := by
  intro hx
  have hn := h.outer (Or.inr hx)
  rcases i with x|x
  · exact hn.1 x.property
  · exact hn.2.1 x.property.1

variable [Fintype V]

lemma valency_pos {x y : V} (e : F.Adj x y) : 0 < valency F x := by
  rw [valency,ncard_neighborSet]
  exact_mod_cast e.degree_pos_left

lemma copies_other (I T A : Set V) :
    copies (channel I (T \ A)) = load (mass I) (T \ A) := by
  funext x
  have h := congrFun (copies_channel I (T \ A)) x
  simpa only [copies_card] using h

lemma Site.disjoint (h : Site U D I T P)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H) : Disjoint F H := by
  have no (x : V) (hx : x ∈ U) (y : V) (e : H.Adj x y) : False := by
    have hh := valency_pos e
    rw [second.degree,copies_other] at hh
    obtain ⟨hi,ht,_⟩ := h.outer (.inl hx)
    simp [mass,load,Set.disjoint_left.mp h.channels hx,hi,ht] at hh
  refine SimpleGraph.disjoint_left.mpr fun x y e f => ?_
  exact (first.contact e).elim (fun hx => no x hx y f) (fun hy => no y hy x f.symm)

lemma Site.combine (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H) :
    Realized G (U ∪ D ∪ T) (fun v => 2 * mass I v + mass P v) (F ⊔ H) := by
  refine ⟨sup_le first.allowed second.allowed,?_,?_⟩
  · rintro x y (e | e)
    · exact (first.contact e).imp (fun a => .inl (.inl a)) (fun a => .inl (.inl a))
    · exact (second.contact e).imp (fun a => .inl (.inr a)) (fun a => .inl (.inr a))
  · intro x
    rw [valency_sup (h.disjoint first second),first.degree,second.degree,
      copies_withPairs,copies_other]
    have tips : mass A x + mass (T \ A) x = mass T x := by
      by_cases hx : x ∈ A
      · simp [mass,hx,sub hx]
      · simp [mass,hx]
    have ends : mass (U ∪ D ∪ T) x = mass U x + mass D x + mass T x := by
      by_cases hu : x ∈ U
      · simp [mass,hu,Set.disjoint_left.mp h.channels hu,(h.outer (.inl hu)).2.1]
      by_cases hd : x ∈ D
      · simp [mass,hu,hd,(h.outer (.inr hd)).2.1]
      · simp [mass,hu,hd]
    simp only [load]
    omega

theorem Site.links (h : Site U D I T P) (sub : A ⊆ T)
    (first : Realized G U (copies (withPairs I A P)) F)
    (second : Realized G D (copies (channel I (T \ A))) H)
    (hq : valency Q = mass P) :
    Links (F ⊔ H ⊔ Q) (U ∪ D ∪ T) (I ∪ P) := by
  have hs : Q.support ⊆ I ∪ P := by
    intro x hx
    obtain ⟨y,e⟩ := Q.mem_support.mp hx
    have hh := valency_pos e
    rw [hq,mass] at hh
    split at hh
    next he => exact .inr he
    next => omega
  have hm (x : V) : valency Q x ≤ 1 := by rw [hq,mass]; split <;> omega
  refine (restore_pairs (h.combine sub first second) h.apart hs hm ?_).1
  intro x
  rw [hq]
  by_cases hx : x ∈ P
  · have hi : x ∉ I := fun hi => Set.disjoint_left.mp h.pairs hx (.inl hi)
    simp [mass,hx,hi]
  · simp [mass,hx]

/-- Both independent applications of the layer theorem can be used as
they stand. In particular the two copies of an unused vertex receive
different neighbours and the specified pairs belong to the first channel. -/
theorem Site.realize (h : Site U D I T P) (sub : A ⊆ T)
    (hq : valency Q = mass P) (qg : Q ≤ G)
    {H₁ : SimpleGraph U} {H₂ : SimpleGraph D}
    {L₁ : (I ⊕ A) ⊕ P → U → Prop} {L₂ : I ⊕ (T \ A : Set V) → D → Prop}
    (inner₁ : ∀ ⦃x y⦄, H₁.Adj x y → G.Adj x.val y.val)
    (outer₁ : ∀ i x, L₁ i x → G.Adj (withPairs I A P i) x.val)
    (inner₂ : ∀ ⦃x y⦄, H₂.Adj x y → G.Adj x.val y.val)
    (outer₂ : ∀ i x, L₂ i x → G.Adj (channel I (T \ A) i) x.val)
    (m₁ : ∃ m : (adjoin H₁ L₁).Subgraph, m.IsPerfectMatching)
    (m₂ : ∃ m : (adjoin H₂ L₂).Subgraph, m.IsPerfectMatching) :
    ∃ F H, Realized G U (copies (withPairs I A P)) F ∧
      Realized G D (copies (channel I (T \ A))) H ∧
      (F ⊔ H ⊔ Q) ≤ G ∧ Links (F ⊔ H ⊔ Q) (U ∪ D ∪ T) (I ∪ P) := by
  obtain ⟨F,hF⟩ := Cancel.realize (h.offFirst sub) inner₁ outer₁ m₁
  obtain ⟨H,hH⟩ := Cancel.realize (h.offSecond A) inner₂ outer₂ m₂
  exact ⟨F,H,hF,hH,sup_le (sup_le hF.allowed hH.allowed) qg,h.links sub hF hH hq⟩

end VTHam.Join.Cancel
