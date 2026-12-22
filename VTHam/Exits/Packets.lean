import VTHam.Exits.Colors
import Chvatal.MakeSwitch
import Chvatal.Access.Transport

/-!
A packet consists of two disjoint accessed switches, joined by an
edge between their starting vertices. Entering anywhere in the packet
allows us to keep the *other* switch. We charge the exact integral
fourth-power bound from the CFS Lean theorem.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V} {x y a b : V}

private lemma back_to_start (w : G.Walk a b) (hx : x ∈ w.support) :
    ∃ p : G.Walk x a, ∀ z ∈ p.support, z ∈ w.support := by
  induction w with
  | nil =>
    simp at hx
    subst x
    exact ⟨.nil, fun _ h ↦ h⟩
  | @cons a b c e w ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with h | h
    · subst x
      exact ⟨.nil, by simp⟩
    · obtain ⟨p, hp⟩ := ih h
      refine ⟨p.concat e.symm, ?_⟩
      intro z hz
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rw [Walk.support_cons, List.mem_cons]
      exact hz.elim (fun hm ↦ .inr (hp z hm)) Or.inl

/-- Both pairings are available inside the sacrificed switch. They
connect every vertex to the designated terminal. -/
lemma switch_return (S : CycleSwitch G) (hx : x ∈ S.vertices) :
    ∃ p : G.Walk x S.a, ∀ z ∈ p.support, z ∈ S.vertices := by
  rcases (S.spans false _).mp hx with hl | hr
  · obtain ⟨p, hp⟩ := back_to_start (S.left false) hl
    exact ⟨p, fun z h ↦ (S.spans false z).mpr (.inl (hp z h))⟩
  · obtain ⟨p, hp⟩ := back_to_start (S.right true) hr
    refine ⟨p.append (S.left true).reverse, ?_⟩
    intro z hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.elim (fun h ↦ (S.spans false z).mpr (.inr (hp z h)))
      (fun h ↦ (S.spans true z).mpr (.inl h))

lemma item_return (A : AccessedSwitch G a) (hx : x ∈ A.vertices) :
    ∃ p : G.Walk x a, ∀ z ∈ p.support, z ∈ A.vertices := by
  rcases hx with hx | hx
  · obtain ⟨p, hp⟩ := switch_return A.switch hx
    refine ⟨p.append A.access.reverse, ?_⟩
    intro z hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.imp (hp z) id
  · obtain ⟨p, hp⟩ := back_to_start A.access hx
    exact ⟨p, fun z h ↦ .inr (hp z h)⟩

/-- Retain B and use part of A for the access. Repeated vertices can
be bypassed before prepending this access. -/
lemma sacrifice (A : AccessedSwitch G a) (B : AccessedSwitch G b) (e : G.Adj a b)
    (disj : Disjoint A.vertices B.vertices) (hx : x ∈ A.vertices) :
    ∃ R : AccessedSwitch G x, R.switch = B.switch ∧
      x ∉ R.switch.vertices ∧ R.vertices ⊆ A.vertices ∪ B.vertices := by
  obtain ⟨w, hw⟩ := item_return A hx
  let p := (w.concat e).bypass
  have inside (z : V) (hz : z ∈ p.support) : z ∈ A.vertices ∨ z = b := by
    have h := (w.concat e).support_bypass_subset_support hz
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at h
    exact h.imp (hw z) id
  have meet (z) (hz : z ∈ p.support) (hb : z ∈ B.vertices) : z = b :=
    (inside z hz).resolve_left (fun ha ↦ Set.disjoint_left.mp disj ha hb)
  refine ⟨B.prepend p (w.concat e).bypass_isPath meet, rfl,
    fun h ↦ Set.disjoint_left.mp disj hx (.inl h), ?_⟩
  rw [AccessedSwitch.prepend_vertices]
  rintro z (hz | hz)
  · rcases inside z hz with h | rfl
    · exact .inl h
    · exact .inr B.start_mem
  · exact .inr hz

structure Packet (G : SimpleGraph V) where
  a : V
  b : V
  left : AccessedSwitch G a
  right : AccessedSwitch G b
  bridge : G.Adj a b
  disjoint : Disjoint left.vertices right.vertices

namespace Packet

def vertices (P : Packet G) : Set V := P.left.vertices ∪ P.right.vertices

lemma nonempty (P : Packet G) : P.vertices.Nonempty := ⟨P.a, .inl P.left.start_mem⟩

theorem enter (P : Packet G) (hx : x ∈ P.vertices) :
    ∃ R : AccessedSwitch G x, R.vertices ⊆ P.vertices ∧ x ∉ R.switch.vertices ∧
      (R.switch = P.left.switch ∨ R.switch = P.right.switch) := by
  rcases hx with h | h
  · obtain ⟨R, he, hn, hs⟩ := sacrifice P.left P.right P.bridge P.disjoint h
    exact ⟨R, hs, hn, .inr he⟩
  · obtain ⟨R, he, hn, hs⟩ := sacrifice P.right P.left P.bridge.symm P.disjoint.symm h
    exact ⟨R, hs.trans (Set.union_comm _ _).le, hn, .inl he⟩

/-- A path may arrive at just a single packet point. Everything else
that was set aside for the packet stays available for the second table. -/
theorem arrive (P : Packet G) (hy : y ∈ P.vertices) (p : G.Walk x y)
    (hp : p.IsPath) (meet : ∀ z ∈ p.support, z ∈ P.vertices → z = y) :
    ∃ R : AccessedSwitch G x, R.vertices ⊆ {z | z ∈ p.support} ∪ P.vertices ∧
      x ∉ R.switch.vertices ∧ R.switch.vertices ⊆ P.vertices ∧
      (R.switch = P.left.switch ∨ R.switch = P.right.switch) ∧
      (∀ z, z ∈ p.support → z ∈ R.access.support) := by
  obtain ⟨A, ha, hn, keep⟩ := P.enter hy
  have disj (z) (hz : z ∈ p.support) (h : z ∈ A.vertices) := meet z hz (ha h)
  refine ⟨A.prepend p hp disj, ?_, ?_, fun _ h ↦ ha (.inl h), keep, ?_⟩
  · rw [AccessedSwitch.prepend_vertices]
    exact Set.union_subset_union_right _ ha
  · intro h
    have he := meet x p.start_mem_support (ha (.inl h))
    exact hn (he ▸ (show x ∈ A.switch.vertices from h))
  · intro z hz
    change z ∈ (p.append A.access).support
    rw [Walk.mem_support_append_iff]
    exact .inl hz

end Packet


namespace Packet

variable {W : Type*} {H : SimpleGraph W}

def map (P : Packet G) (f : G →g H) (hf : Function.Injective f) : Packet H where
  a := f P.a
  b := f P.b
  left := P.left.map f hf
  right := P.right.map f hf
  bridge := f.map_adj P.bridge
  disjoint := by
    rw [AccessedSwitch.map_vertices, AccessedSwitch.map_vertices]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.mp P.disjoint hx (hf he ▸ hy)

lemma map_vertices (P : Packet G) (f : G →g H) (hf : Function.Injective f) :
    (P.map f hf).vertices = f '' P.vertices := by
  unfold vertices map
  simp only [AccessedSwitch.map_vertices, Set.image_union]

end Packet

open MakeSwitch

/-- Integer size bound valid all the way down to small inputs. -/
def armBound (d n : ℕ) := coefficient (denominator (8 * d)) * (Nat.log 2 n + 1) ^ 4

def packetBound (d n : ℕ) := 2 * armBound d n

lemma armBound_mono (d : ℕ) {m n : ℕ} (h : m ≤ n) : armBound d m ≤ armBound d n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) _)

lemma packetBound_mono (d : ℕ) {m n : ℕ} (h : m ≤ n) : packetBound d m ≤ packetBound d n :=
  Nat.mul_le_mul_left _ (armBound_mono d h)

/-- The degree identity used in Chvatal.Access.Patch, here with only
the switch and graph imports needed in this construction. -/
lemma induced_count (G : SimpleGraph V) (Y : Set V) (x : Y) :
    ((G.induce Y).neighborSet x).ncard = (G.neighborSet x.val ∩ Y).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, neighborSet_induce,
    Set.image_preimage_eq_inter_range, Subtype.range_val]

private lemma one_arm [Fintype V] (G : SimpleGraph V) {d q : ℕ}
    (hd : 0 < d) (ht : threshold (8 * d) ≤ q)
    (hi : ∀ x, (G.neighborSet x).ncard ≤ d * q)
    (Y : Set V) (lo : ∀ x, q ≤ 8 * (G.neighborSet x ∩ Y).ncard)
    (x : V) (hx : x ∈ Y) :
    ∃ A : AccessedSwitch G x, A.vertices ⊆ Y ∧ A.vertices.ncard ≤ armBound d (Nat.card V) := by
  classical
  have h₁ (z : Y) : d * q ≤ 8 * d * ((G.induce Y).neighborSet z).ncard := by
    rw [induced_count, Nat.mul_comm 8 d, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (lo _)
  have h₂ (z : Y) : ((G.induce Y).neighborSet z).ncard ≤ d * q := by
    rw [induced_count]
    exact (Set.ncard_le_ncard Set.inter_subset_left).trans (hi _)
  have ht' := ht.trans (Nat.le_mul_of_pos_left q hd)
  obtain ⟨A, ha⟩ := of_degree_ratio (G.induce Y) ⟨x, hx⟩ (by positivity) ht' h₁ h₂
  let f : G.induce Y →g G := (Embedding.induce Y).toHom
  have hf : Function.Injective f := Subtype.val_injective
  have sub : (A.map f hf).vertices ⊆ Y := by
    rw [AccessedSwitch.map_vertices]
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have small : (A.map f hf).vertices.ncard ≤ armBound d (Nat.card V) := by
    rw [AccessedSwitch.map_vertices, Set.ncard_image_of_injective _ hf, Nat.card_eq_fintype_card]
    exact ha.trans (armBound_mono d (Fintype.card_le_of_injective _ hf))
  exact ⟨A.map f hf, sub, small⟩

/-- Every sufficiently high-minimum-degree graph with the prescribed
degree ratio has a small, enterable switch packet. -/
theorem exists_packet (d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) {q : ℕ},
      m ≤ q → (∀ x, q ≤ (G.neighborSet x).ncard) →
      (∀ x, (G.neighborSet x).ncard ≤ d * q) →
      ∃ P : Packet G, P.vertices.ncard ≤ packetBound d (Nat.card V) := by
  obtain ⟨m, hm⟩ := two_colors.{u}
  refine ⟨m + 8192 * d + threshold (8 * d) + 1, ?_⟩
  intro V inst ne G q hq lo hi
  obtain ⟨c, hc⟩ := hm G (d := d) (q := q) (by omega) (by omega) lo hi
  let x : V := Classical.arbitrary V
  have nn : (G.neighborSet x ∩ {y | c y = !c x}).Nonempty := by
    apply (Set.ncard_pos (Set.toFinite _)).mp
    have h := hc x (!c x)
    omega
  obtain ⟨y, hy, hy'⟩ := nn
  obtain ⟨A, hA, a⟩ := one_arm G hd (by omega) hi _ (fun z ↦ hc z (c x)) x rfl
  obtain ⟨B, hB, b⟩ := one_arm G hd (by omega) hi _ (fun z ↦ hc z (!c x)) y hy'
  have disj : Disjoint A.vertices B.vertices := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have he : c x = !c x := (show c z = c x from hA hz).symm.trans (hB hz')
    cases h : c x <;> simp [h] at he
  refine ⟨⟨x, y, A, B, hy, disj⟩, ?_⟩
  change (A.vertices ∪ B.vertices).ncard ≤ 2 * armBound d (Nat.card V)
  rw [two_mul]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add a b)

end VTHam.Exits
