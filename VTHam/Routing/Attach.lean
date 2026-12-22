import VTHam.Routing.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Adding the first edge from the outside layer and, if requested, passing
through one more edge in the last block.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Routing

variable {I V B : Type*} {Γ G : SimpleGraph V} {Z R L : Set V} {P : B → Set V}
  {b : ℕ} {x y : V}

namespace Route

variable (q : Route Γ R P L) (sub : Γ ≤ G) (h : G.Adj x q.first)

def attach (sub : Γ ≤ G) (h : G.Adj x q.first) : G.Walk x q.last :=
  Walk.cons h (q.path.mapLe sub)

@[simp] theorem support_attach :
    (q.attach sub h).support = x :: q.path.support := by
  rw [attach, Walk.support_cons, Walk.support_mapLe_eq_support]

@[simp] theorem edges_attach :
    (q.attach sub h).edges = s(x,q.first) :: q.path.edges := by
  rw [attach, Walk.edges_cons, Walk.edges_mapLe_eq_edges]

theorem simple_attach (hx : x ∉ q.area) : (q.attach sub h).IsPath := by
  rw [Walk.isPath_def, support_attach, List.nodup_cons]
  exact ⟨fun hx' ↦ hx (Or.inl hx'), q.simple.support_nodup⟩

theorem attach_hits (pk : Packing Z R P b) (hx : x ∉ q.area) :
    ∀ v ∈ (q.attach sub h).support, v ∈ P q.block → v = q.last := by
  intro v hv hb
  rw [support_attach, List.mem_cons] at hv
  rcases hv with rfl | hp
  · exact False.elim (hx (.inr hb))
  · exact q.meets_block pk v hp hb

theorem attach_area :
    {v | v ∈ (q.attach sub h).support} ∪ P q.block = insert x q.area := by
  ext v
  simp [Route.area, or_assoc]

theorem pass_pair (pk : Packing Z R P b) (hx : x ∉ q.area)
    (hy : y ∈ P q.block) (e : Γ.Adj q.last y) :
    ((q.attach sub h).concat (sub e)).IsPath := by
  rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
  have fresh : y ∉ (q.attach sub h).support :=
    fun hm ↦ e.ne (q.attach_hits sub h pk hx y hm hy).symm
  exact ⟨fresh, (q.simple_attach sub h hx).support_nodup⟩

theorem pass_inside (hy : y ∈ P q.block) (e : Γ.Adj q.last y) :
    {v | v ∈ ((q.attach sub h).concat (sub e)).support} ⊆ insert x q.area := by
  intro v hv
  change v ∈ ((q.attach sub h).concat (sub e)).support at hv
  simp [Walk.support_concat] at hv
  rcases hv with rfl | hv | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Or.inl hv)
  · exact Set.mem_insert_of_mem _ (Or.inr hy)

end Route

theorem Routes.attach_disjoint {A : I → Set V} (q : Routes Γ R P A)
    (pk : Packing Z R P b) {a : I → V} (inj : Function.Injective a)
    (out : ∀ i, a i ∉ Z) :
    Pairwise (fun i j ↦ Disjoint (insert (a i) (q.get i).area)
      (insert (a j) (q.get j).area)) := by
  intro i j h
  rw [Set.disjoint_left]
  rintro v (hv | hv) (hw | hw)
  · exact h (inj (hv.symm.trans hw))
  · exact out i (hv ▸ (q.get j).inside pk hw)
  · exact out j (hw ▸ (q.get i).inside pk hv)
  · exact Set.disjoint_left.mp (q.disjoint h) hv hw

end VTHam.Routing
