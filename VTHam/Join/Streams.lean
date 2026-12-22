import VTHam.Join.Options
import VTHam.Join.Reserve
import VTHam.Routing.Attach

/-! # Reading the insertion and gate incidence data from disjoint paths -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Chvatal Chvatal.SwitchPath VTHam.Routing
open scoped Classical

variable {V B I K : Type*} {G Γ : SimpleGraph V} {R Z : Set V}
    {P : B → Set V} {L : I → Set V} {n : ℕ}

def middle (p : I → SwitchPath G) : Set V :=
  {v | (∃ i, v ∈ (p i).vertices) ∧ ¬∃ i, v ∈ (p i).ends}

lemma routes_degree (p : I → SwitchPath G) (sep : SwitchPath.Separated p)
    (v : V) : valency (unionGraph p) v =
      mass (Set.range fun i => (p i).src) v + 2 * mass (middle p) v +
      mass (Set.range fun i => (p i).dst) v := by
  let X := Set.range fun i => (p i).src
  let Y := Set.range fun i => (p i).dst
  have dis : Disjoint X Y := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨i,rfl⟩ ⟨j,hj⟩
    have he : (p i).src ∈ (p j).vertices := (p j).ends_subset (.inr hj.symm)
    by_cases h : i = j
    · subst j
      exact (p i).ne hj.symm
    · exact Set.disjoint_left.mp (sep h) ((p i).ends_subset (.inl rfl)) he
  have ends : (∃ i, v ∈ (p i).ends) ↔ (v ∈ X ∨ v ∈ Y) := by
    constructor
    · rintro ⟨i,h|h⟩
      · exact .inl ⟨i,h.symm⟩
      · exact .inr ⟨i,h.symm⟩
    · rintro (⟨i,h⟩|⟨i,h⟩)
      · exact ⟨i,.inl h.symm⟩
      · exact ⟨i,.inr h.symm⟩
  change valency _ v = mass X v + 2 * mass (middle p) v + mass Y v
  rw [valency]
  by_cases he : ∃ i, v ∈ (p i).ends
  · rw [sep.degree_end he]
    have hn : v ∉ middle p := fun hv => hv.2 he
    rcases ends.mp he with hx | hy
    · simp [mass,hx,hn,Set.disjoint_left.mp dis hx]
    · simp [mass,hy,hn,Set.disjoint_right.mp dis hy]
  have hn := mt ends.mpr he
  have hx : v ∉ X := fun h => hn (.inl h)
  have hy : v ∉ Y := fun h => hn (.inr h)
  by_cases hv : ∃ i, v ∈ (p i).vertices
  · have hm : v ∈ middle p := ⟨hv,he⟩
    rw [sep.degree_internal hv he]
    simp [mass,hx,hy,hm]
  · have hm : v ∉ middle p := fun h => hv h.1
    rw [degree_outside hv]
    simp [mass,hx,hy,hm]

namespace Paths

variable (q : Routes Γ R P L) (pk : Packing Z R P n)
    (a : I → V) (out : ∀ i, a i ∉ Z)
    (sub : Γ ≤ G) (edge : ∀ i, G.Adj (a i) (q.get i).first)

def attach (i : I) : SwitchPath G where
  src := a i
  dst := (q.get i).last
  walk := (q.get i).attach sub (edge i)
  simple := (q.get i).simple_attach sub (edge i) (fun h => out i ((q.get i).inside pk h))
  ne := fun he => out i (he.symm ▸ (q.get i).inside pk (q.get i).last_mem)

lemma attach_sep (inj : Function.Injective a) :
    SwitchPath.Separated (attach q pk a out sub edge) := by
  intro i j hij
  have inside (k : I) :
      (attach q pk a out sub edge k).vertices ⊆ insert (a k) (q.get k).area := by
    intro v h
    change v ∈ ((q.get k).attach sub (edge k)).support at h
    rw [Route.support_attach,List.mem_cons] at h
    exact h.imp id Or.inl
  exact (q.attach_disjoint pk inj out hij).mono (inside i) (inside j)

variable (z : I → V) (target : ∀ i, z i ∈ P (q.get i).block)
    (pair : ∀ i, Γ.Adj (q.get i).last (z i))

def extension (i : I) : SwitchPath G where
  src := a i
  dst := z i
  walk := ((q.get i).attach sub (edge i)).concat (sub (pair i))
  simple := (q.get i).pass_pair sub (edge i) pk
    (fun h => out i ((q.get i).inside pk h)) (target i) (pair i)
  ne := fun he => out i (he.symm ▸ pk.inside _ (target i))

lemma extension_sep (inj : Function.Injective a) :
    SwitchPath.Separated (extension q pk a out sub edge z target pair) := by
  intro i j hij
  exact (q.attach_disjoint pk inj out hij).mono
    ((q.get i).pass_inside sub (edge i) (target i) (pair i))
    ((q.get j).pass_inside sub (edge j) (target j) (pair j))

end Paths

/-- The gate contact for a free point is the entry vertex of its pair.
Separation follows from the areas already reserved by the list lemma. -/
def routes_to_options {free : Set V} {D : SimpleGraph V} {J : K → SimpleGraph V}
    {L : free → Set V} (q : Routes Γ R P L) (gate : free → K)
    (along : ∀ x, D.Reachable x.val (q.get x).last)
    (contact : ∀ x, ∃ y, D.Adj (q.get x).last y ∧ (J (gate x)).Adj (q.get x).last y) :
    FreeRoutes D J free where
  dest x := (q.get x).last
  gate := gate
  disjoint := by
    intro x y h
    by_contra hn
    apply Set.disjoint_left.mp (q.disjoint hn) (q.get x).last_mem
    change (q.get x).last = (q.get y).last at h
    rw [h]
    exact (q.get y).last_mem
  along := along
  contact := contact

end VTHam.Join.Cancel
