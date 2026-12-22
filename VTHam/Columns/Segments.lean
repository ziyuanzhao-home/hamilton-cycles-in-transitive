import VTHam.Join.Links
import VTHam.Join.Layout

/-!
Degree and reachability certificates for unions of paths. The next
steps will glue two families at their common degree-one vertices.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Columns
open Join.Cancel
variable {V : Type*} {G H : SimpleGraph V} {U B Z E : Set V}

structure Degrees (G : SimpleGraph V) (U E : Set V) : Prop where
  ends : E ⊆ U
  degree : ∀ v, valency G v + mass E v = 2 * mass U v

structure Segments (G : SimpleGraph V) (U E : Set V) : Prop extends Degrees G U E where
  reaches : ∀ v ∈ U, ∃ w ∈ E, G.Reachable v w

namespace Degrees
variable (h : Degrees G U E)

include h in
lemma at_end {x} (hx : x ∈ E) : (G.neighborSet x).ncard = 1 := by
  have d := h.degree x
  simp only [mass,hx,h.ends hx,ite_true,valency] at d
  omega

include h in
lemma at_middle {x} (hx : x ∈ U) (hy : x ∉ E) : (G.neighborSet x).ncard = 2 := by
  have d := h.degree x
  simp [mass,hx,hy,valency] at d <;> omega

include h in
lemma outside {x} (hx : x ∉ U) : (G.neighborSet x).ncard = 0 := by
  have d := h.degree x
  have hy : x ∉ E := fun e ↦ hx (h.ends e)
  simpa [mass,hx,hy,valency] using d

include h in
lemma support [Finite V] : G.support = U := by
  ext x
  have eq : x ∈ G.support ↔ 0 < (G.neighborSet x).ncard :=
    (Set.ncard_pos (G.neighborSet x).toFinite).symm
  rw [eq]
  by_cases he : x ∈ E
  · simp [h.at_end he,h.ends he]
  by_cases hu : x ∈ U
  · simp [h.at_middle hu he,hu]
  · simp [h.outside hu,hu]

include h in
lemma adj [Finite V] {x y} (e : G.Adj x y) : x ∈ U := h.support ▸ e.left_mem_support

variable [Fintype V]

include h in
lemma glue (f : Degrees H B Z) (common : U ∩ B = E ∩ Z) (off : Disjoint G H) :
    Degrees (G ⊔ H) (U ∪ B) ((E \ Z) ∪ (Z \ E)) := by
  refine ⟨fun x hx ↦ hx.elim (fun e ↦ .inl (h.ends e.1)) (fun e ↦ .inr (f.ends e.1)),?_⟩
  intro x
  have hg := h.degree x
  have hh := f.degree x
  have i : x ∈ U ∧ x ∈ B ↔ x ∈ E ∧ x ∈ Z := Set.ext_iff.mp common x
  have e : x ∈ E → x ∈ U := fun ex ↦ h.ends ex
  have g : x ∈ Z → x ∈ B := fun ex ↦ f.ends ex
  rw [valency_sup off]
  by_cases hu : x ∈ U <;> by_cases hb : x ∈ B <;> by_cases he : x ∈ E <;>
    by_cases hz : x ∈ Z <;> simp [mass,hu,hb,he,hz] at * <;> omega

end Degrees

namespace Segments

theorem of_links (h : Join.Cancel.Links G E U) : Segments G (E ∪ U) E := by
  constructor
  · refine ⟨Set.subset_union_left,fun x ↦ ?_⟩
    rw [h.degree,mass_union h.apart]
    omega
  rintro v (hv|hv)
  · exact ⟨v,hv,.rfl⟩
  · obtain ⟨w,hw,e⟩ := h.exposed _ hv
    exact ⟨w,hw,e.reachable⟩

theorem of_matching (h : valency G = mass E) : Segments G E E := by
  refine ⟨⟨Set.Subset.rfl,?_⟩,fun v hv ↦ ⟨v,hv,.rfl⟩⟩
  intro x
  rw [h]
  omega

lemma combine [Fintype V] (a : Segments G U E) (b : Segments H B Z)
    (apart : Disjoint U B) : Segments (G ⊔ H) (U ∪ B) (E ∪ Z) := by
  have d := apart.mono a.ends b.ends
  have off : Disjoint G H := SimpleGraph.disjoint_left.mpr
    fun _ _ e h ↦ Set.disjoint_left.mp apart (a.adj e) (b.adj h)
  constructor
  · refine ⟨Set.union_subset_union a.ends b.ends,fun x ↦ ?_⟩
    rw [valency_sup off,mass_union d,mass_union apart]
    have := a.degree x
    have h := b.degree x
    omega
  rintro x (hx|hx)
  · obtain ⟨y,hy,r⟩ := a.reaches _ hx
    exact ⟨y,.inl hy,r.mono le_sup_left⟩
  · obtain ⟨y,hy,r⟩ := b.reaches _ hx
    exact ⟨y,.inr hy,r.mono le_sup_right⟩

end Segments
end VTHam.Columns
