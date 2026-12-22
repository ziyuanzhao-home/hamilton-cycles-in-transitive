import VTHam.Front.Arrows
import VTHam.Join.Wired

/-!
Choose the cuts, route both ends and connect the resulting switches.
The same certificate is used for the reserve payment and the last
gate flips. The unused part of the reserve is determined only now.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Front
open Cuts Columns Chvatal.Access Exits Routing Join

variable {V : Type} {k b t : ℕ} {A : Circuit V k} {Z₁ Z₂ U E Z : Set V}
  {G R H : SimpleGraph V} {side : V → Bool}

structure Opened (A : Circuit V k) (H R : SimpleGraph V) (P : Fifteen G Z E t) where
  I : Type
  finite : Finite I
  r : I → V
  z : I → V
  M : Prepared G r E
  approach : Approaches G H R Z r z
  wired : Wired approach.e P M
  C : SimpleGraph V
  ordinary : Ordinary A C
  roots : C.support = Set.range r
  matching : ∀ v, (C.neighborSet v).ncard ≤ 1
  m : ℕ
  short : 2*m ≤ k
  cover : A.track.Covered C.edgeSet m

theorem open_first [Finite V] (eligible : Eligible A U side) (ne : Nonempty A.X)
    (ref : References R U Z₁ Z₂ side) (banks : Banks G H Z₁ Z₂ b)
    (P : Fifteen G (Z₁ ∪ Z₂) E t) (rs : R ≤ G) (ht : 0 < t)
    (off : Disjoint (Z₁ ∪ Z₂) E) (out : Disjoint A.graph.support E)
    (scale : 6*(9*b^2*A.port.cap) ≤ k) : Nonempty (Opened A H R P) := by
  let _ := A.finite
  obtain ⟨p⟩ := Cuts.select (s := eligible.starts ref) banks rs eligible.freq
    A.track_long A.pos scale
  obtain ⟨M,w⟩ := p.connect P ht banks.sub off (out.mono_left (support_mono A.marked_le))
  exact ⟨_,inferInstance,_,_,M,p.routes,w,_,eligible.ordinary p.cut,
    eligible.orient.support p.cut,eligible.orient.matching p.cut,_,p.small,p.cover⟩

namespace Opened
variable {P : Fifteen G Z E t} (d : Opened A H R P)

lemma cuts [Fintype V] [DecidableEq V] : d.C ≤ A.graph := d.ordinary.sub.trans A.marked_le

lemma subset [Fintype V] [DecidableEq V] : Set.range d.r ⊆ A.graph.support :=
  d.roots ▸ (show d.C.support ⊆ A.graph.support from support_mono d.cuts)

lemma used : occupied d.M ⊆ Set.range d.r ∪ (Z ∪ E) :=
  d.approach.occupied_subset d.wired

lemma valency [Fintype V] :
    Cancel.valency d.C = Cancel.mass (Set.range d.r) := by
  funext x
  rw [← d.roots,Cancel.valency,Cancel.mass]
  have le := d.matching x
  have he : x ∈ d.C.support ↔ 0 < (d.C.neighborSet x).ncard :=
    (Set.ncard_pos (d.C.neighborSet x).toFinite).symm
  rw [he]
  split <;> omega

end Opened
end VTHam.Front
