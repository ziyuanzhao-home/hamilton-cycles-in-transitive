import VTHam.Join.Gates
import VTHam.Exits.Rewire

/-!
# Joining opened tables to actual switches

Adapted from the switch-change argument in Chvatal.Switches and the
maximal-reachability argument in Chvatal.Hamiltonian. Deleted vertices
remain isolated in the ambient vertex type. The exterior graph may
already contain prescribed edges outside G.
-/

noncomputable section

namespace VTHam.Join

open SimpleGraph Chvatal Chvatal.Access Chvatal.SwitchPath
open VTHam.Exits
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V}
    (M : Prepared G r E) (T : SimpleGraph V) (s : I → Bool)

def factor : SimpleGraph V := Blue.graph M s ⊔ T

lemma inner_le (k : I × Bool) :
    (Blue.inner M s k).graph ≤ factor M T s :=
  le_sup_of_le_left (le_sup_of_le_left (le_unionGraph _ _))

lemma outer_le (j : I ⊕ M.exits.paths) :
    (Blue.outer M j).graph ≤ factor M T s :=
  le_sup_of_le_left (le_sup_of_le_right (le_unionGraph _ _))

lemma change (i : I) :
    ∃ t, Nonempty (SwitchChange (factor M T s) (factor M T t) (M.item i).switch.vertices) := by
  let t := Function.update s i (!(s i))
  have hi : t i = !(s i) := Function.update_self ..
  let W := (M.item i).switch
  have hp : (W.first (s i)).graph ≤ factor M T s := inner_le M T s (i,false)
  have hq : (W.second (!(s i))).graph ≤ factor M T s := inner_le M T s (i,true)
  have hr : (W.first (!(s i))).graph ≤ factor M T t := by
    rw [← hi]
    exact inner_le M T t (i,false)
  have hs : (W.second (s i)).graph ≤ factor M T t := by
    have h : (W.second (!(t i))).graph ≤ factor M T t := inner_le M T t (i,true)
    rwa [hi, Bool.not_not] at h
  refine ⟨t,⟨{
    a := W.a
    b := W.b (s i)
    c := W.b (!(s i))
    d := W.d
    p := (W.first (s i)).inGraph hp
    q := (W.second (!(s i))).inGraph hq
    r := (W.first (!(s i))).inGraph hr
    s := (W.second (s i)).inGraph hs
    path_p := (W.first (s i)).inGraph_path hp
    old := ?_
    new := ?_
    keep := ?_
  }⟩⟩
  · intro x
    rw [inGraph_support, inGraph_support]
    exact W.spans (s i) x
  · intro x
    rw [inGraph_support, inGraph_support]
    have h := W.spans (!(s i)) x
    rwa [Bool.not_not] at h
  · rintro x y ((ein | eout) | eT) ep eq
    · obtain ⟨⟨k,b⟩,ek⟩ := iSup_adj.mp ein
      by_cases hk : k = i
      · subst k
        cases b
        · exact (ep (((W.first (s i)).inGraph_adj hp).mpr ek)).elim
        · exact (eq (((W.second (!(s i))).inGraph_adj hq).mpr ek)).elim
      · apply inner_le M T t (k,b)
        have ht : t k = s k := Function.update_of_ne hk _ _
        change ((M.item k).switch.pair (t k) b).graph.Adj x y
        rw [ht]
        exact ek
    · exact .inl (.inr eout)
    · exact .inr eT

lemma root_contact (i : I) :
    (factor M T s).Reachable (r i) (M.item i).switch.a :=
  (Blue.tap M i).reaches (outer_le M T s (.inl i))
    ((Blue.tap M i).ends_subset (.inl rfl)) ((Blue.tap M i).ends_subset (.inr rfl))

lemma exit_contact (p : M.exits.paths) {v : V} (hv : v ∈ p.val.vertices) :
    ∃ i, ∃ x ∈ (M.item i).switch.vertices, (factor M T s).Reachable v x := by
  have hx : p.val.src ∈ p.val.ends := Or.inl rfl
  have he : p.val.src ∈ pairedEnds M.exits.paths := ⟨p.val,p.property,hx⟩
  rw [M.exits.all] at he
  obtain ⟨i,hi⟩ := he
  exact ⟨i,_,(M.item i).switch.exits_subset hi,
    p.val.reaches (outer_le M T s (.inr p)) hv (p.val.ends_subset hx)⟩

lemma contact {U : Set V} (hroot : Rooted T (M.remaining ∩ U) (Set.range r))
    (v : V) (hv : v ∈ U) :
    ∃ i, ∃ x ∈ (M.item i).switch.vertices, (factor M T s).Reachable v x := by
  by_cases hm : v ∈ M.remaining
  · obtain ⟨_,⟨i,rfl⟩,h⟩ := hroot v ⟨hm,hv⟩
    exact ⟨i,_,(M.item i).switch.start_mem,
      (h.mono le_sup_right).trans (root_contact M T s i)⟩
  by_cases h : ∃ i, v ∈ (M.item i).vertices
  · obtain ⟨i,hv' | hv'⟩ := h
    · exact ⟨i,v,hv',.rfl⟩
    · exact ⟨i,_,(M.item i).switch.start_mem,
        (Blue.tap M i).reaches (outer_le M T s (.inl i)) hv'
          ((Blue.tap M i).ends_subset (.inr rfl))⟩
  have hx : ∃ p ∈ M.exits.paths, v ∈ p.vertices :=
    Classical.byContradiction fun hn => hm ⟨h,hn⟩
  obtain ⟨p,hp,he⟩ := hx
  exact exit_contact M T s ⟨p,hp⟩ he

lemma link (i j : I) (e : M.exits.tree.Adj i j) :
    ∃ x ∈ (M.item i).switch.vertices, ∃ y ∈ (M.item j).switch.vertices,
      (factor M T s).Reachable x y := by
  obtain ⟨p,hp,x,hx,y,hy,hx',hy'⟩ := M.exits.witness i j e
  exact ⟨x,(M.item i).switch.exits_subset hx,y,(M.item j).switch.exits_subset hy,
    p.reaches (outer_le M T s (.inr ⟨p,hp⟩)) (p.ends_subset hx') (p.ends_subset hy')⟩

/-- Joining the switches only requires coverage on U. In particular any
number of deleted vertices may be left isolated outside U. -/
theorem connect_active [Finite V] {U : Set V}
    (hroot : Rooted T (M.remaining ∩ U) (Set.range r))
    (hcyc : ∀ σ, (factor M T σ).IsCycles) :
    ∃ σ, ∀ x ∈ U, ∀ y ∈ U, (factor M T σ).Reachable x y := by
  obtain ⟨σ,_,hmax⟩ := Set.Finite.exists_maximalFor'
    (fun σ => (factor M T σ).Reachable) Set.univ (Set.toFinite _) Set.univ_nonempty
  have joined (i : I) : ∀ x ∈ (M.item i).switch.vertices,
      ∀ y ∈ (M.item i).switch.vertices, (factor M T σ).Reachable x y := by
    obtain ⟨τ,⟨t⟩⟩ := change M T σ i
    apply t.joined
    by_contra hn
    have hlt := t.merges (hcyc σ) hn
    exact hlt.not_ge (hmax (Set.mem_univ τ) hlt.le)
  let z (i : I) := (M.item i).switch.a
  have hz (i : I) : z i ∈ (M.item i).switch.vertices := (M.item i).switch.start_mem
  have span (i j : I) : (factor M T σ).Reachable (z i) (z j) := by
    have h := M.exits.isTree.connected i j
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .rfl
    | @tail a b _ e ih =>
      obtain ⟨x,hx,y,hy,hxy⟩ := link M T σ a b e
      exact ih.trans ((joined a _ (hz a) _ hx).trans
        (hxy.trans (joined b _ hy _ (hz b))))
  refine ⟨σ,fun x hx y hy => ?_⟩
  obtain ⟨i,u,hu,hxu⟩ := contact M T σ hroot x hx
  obtain ⟨j,w,hw,hyw⟩ := contact M T σ hroot y hy
  exact (hxu.trans (joined i _ hu _ (hz i))).trans
    ((span i j).trans ((joined j _ (hz j) _ hw).trans hyw.symm))

end VTHam.Join
