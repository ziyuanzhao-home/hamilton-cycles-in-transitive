import VTCommon.Shore
import VTCommon.Kernel

noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace VT73.Ten.Layers
open VT73.Orientation VT73.Ten.Shortcuts

variable {V : Type} {A B T : Finset V} {Q : Finset (Finset V)}
  {G H : SimpleGraph V} {k : ℕ}

lemma Tiles.number (t : Tiles G A k Q T) (pos : 0 < k) : Q.card = A.card / k := by
  have whole : Q.biUnion id = A := by ext u; simp [t.cover]
  have dis : Set.PairwiseDisjoint (↑Q : Set (Finset V)) id := by
    intro B b C c ne
    exact Finset.disjoint_left.mpr fun u h g => ne (t.unique B b C c u h g)
  have tot := card_biUnion dis
  rw [whole, ← add_sum_erase Q _ t.last] at tot
  have each : (∑ B ∈ Q.erase T, (id B).card) = (Q.erase T).card * k := by
    calc
      _ = ∑ _B ∈ Q.erase T, k := sum_congr rfl fun B h =>
        t.full B (mem_of_mem_erase h) (mem_erase.mp h).1
      _ = _ := by simp
  rw [each] at tot
  have one := t.size _ t.last
  rw [tot, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt_le
    (by simpa using one.1 : 1 * k ≤ (id T).card)
    (by simpa using one.2 : (id T).card < (1+1) * k)]
  exact (card_erase_add_one t.last).symm.trans (Nat.add_comm ..)

/-- Vertices not in the partition can be sent to the distinguished block. -/
def Tiles.cell (t : Tiles G A k Q T) (x : V) : Finset V :=
  if h : x ∈ A then ((t.cover x).mp h).choose else T

lemma Tiles.cell_eq (t : Tiles G A k Q T) {x : V} (b : B ∈ Q) (h : x ∈ B) :
    t.cell x = B := by
  have a := t.sub b h
  rw [cell, dif_pos a]
  obtain ⟨mem,contains⟩ := ((t.cover x).mp a).choose_spec
  exact t.unique _ mem _ b x contains h

variable [Fintype V]

def edgeCost (G : SimpleGraph V) (f : V → ℝ) :=
  ∑ x, ∑ y, if G.Adj x y then gap f x y else 0

/-- The two ends can be counted around their common neighbour. -/
theorem through_middle {D : ℝ} (bound : ∀ t, ((H.neighborSet t).ncard:ℝ) ≤ D)
    (A : Finset V) (f : V → ℝ) :
    billOn H A A f ≤ 2*D * edgeCost H f := by
  let N (t : V) := univ.filter (H.Adj t)
  have n (t : V) : ((N t).card:ℝ) ≤ D := by
    have he : (↑(N t) : Set V) = H.neighborSet t := by ext u; simp [N]
    rw [← Set.ncard_coe_finset, he]; exact bound t
  let F (t u v : V) := if H.Adj t u ∧ H.Adj t v then gap f u v else 0
  have nn (t u v) : 0 ≤ F t u v := by unfold F; split <;> simp [gap]
  have pair (u v) : (if two H u v then gap f u v else 0) ≤ ∑ t, F t u v := by
    split
    · next e =>
      obtain ⟨t,a,b⟩ := e
      exact (show gap f u v = F t u v by simp [F,a.symm,b]).le.trans
        (single_le_sum (f := fun z => F z u v) (fun z _ => nn z u v) (mem_univ t))
    · exact sum_nonneg fun _ _ => nn .. 
  have mid (t) : (∑ u, ∑ v, F t u v) ≤
      2*D * (∑ u, if H.Adj t u then gap f t u else 0) := by
    have eq : (∑ u, ∑ v, F t u v) = ∑ u ∈ N t, ∑ v ∈ N t, gap f u v := by
      rw [show N t = univ.filter (H.Adj t) from rfl, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases a : H.Adj t u
      · simp [a,F,sum_filter]
      · simp [a,F]
    rw [eq, ← sum_filter]
    change _ ≤ _ * ∑ u ∈ N t, gap f t u
    calc
      _ ≤ ∑ u ∈ N t, ∑ v ∈ N t, (gap f t u + gap f t v) := by
        apply sum_le_sum
        intro u _
        apply sum_le_sum
        intro v _
        simpa only [gap_swap f u t] using gap_trans f u t v
      _ = 2*((N t).card:ℝ) * ∑ u ∈ N t, gap f t u := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr; exact n t)
        (sum_nonneg fun _ _ => gap_nn ..)
  calc
    _ ≤ ∑ u ∈ A, ∑ v ∈ A, ∑ t, F t u v :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => pair _ _
    _ ≤ ∑ u, ∑ v, ∑ t, F t u v := by
      calc
        _ ≤ ∑ u ∈ A, ∑ v, ∑ t, F t u v :=
          sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun v _ _ => sum_nonneg fun t _ => nn t u v)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun u _ _ => sum_nonneg fun v _ => sum_nonneg fun t _ => nn t u v)
    _ = ∑ t, ∑ u, ∑ v, F t u v := by
      simp_rw [show ∀ u, (∑ v, ∑ t, F t u v) = ∑ t, ∑ v, F t u v from fun u => sum_comm]
      rw [sum_comm]
    _ ≤ _ := by rw [edgeCost,mul_sum]; exact sum_le_sum fun _ _ => mid _

structure Backbone (G H : SimpleGraph V) (R : Weight V) (d : ℝ) : Prop where
  sub : H ≤ G
  connected : H.Connected
  degrees : ∀ x, d/2 ≤ ((H.neighborSet x).ncard : ℝ) ∧ ((H.neighborSet x).ncard : ℝ) ≤ 2*d
  cuts : ∀ f, Binary f → d*R.energy f ≤ edgeCost H f ∧ edgeCost H f ≤ 4*d*R.energy f

structure Blocks (G : SimpleGraph V) (R : Weight V) (A : Finset V) (k : ℕ)
    (L : ℝ) (P : Finset (Finset V)) (T : Finset V) : Prop extends Tiles G A k P T where
  short : (↑(24*k:ℕ) : ℝ) ≤ L^10
  cost : ∀ f, Binary f → ∀ z, Within P z →
    ∑ x ∈ A, gap f x (z x) ≤ L^10 * R.energy f

theorem Backbone.blocks {R : Weight V} {d L : ℝ} (b : Backbone G H R d) (dn : 0 ≤ d)
    (side : shore G A) (kp : 0 < k) (big : k ≤ A.card)
    (short : ((24*k:ℕ):ℝ) ≤ L^10) (budget : 64*(k:ℝ)*d^2 ≤ L^10) :
    ∃ Q T, Blocks G R A k L Q T := by
  obtain ⟨P,T,tiles,h⟩ := short_partition b.connected b.sub side kp big
  refine ⟨P,T,tiles,short,?_⟩
  intro f bin z hz
  have step := (through_middle (fun t => (b.degrees t).2) A f).trans
    (mul_le_mul_of_nonneg_left (b.cuts f bin).2 (show 0 ≤ 2*(2*d) by positivity))
  have fee := (h f z hz).trans (mul_le_mul_of_nonneg_left step (by positivity))
  exact fee.trans (by
    convert mul_le_mul_of_nonneg_right budget (R.energy_nonneg f) using 1
    <;> ring)

theorem shore_size {d : ℕ} (conn : G.Connected) (regular : Regular G d)
    (dp : 0 < d) (s : shore G A) : d ≤ A.card := by
  have large (u : V) (hu : u ∉ A) : d ≤ A.card := by
    have sub : G.neighborSet u ⊆ ↑A := fun v hv => (s v u (show G.Adj u v from hv).symm).mpr hu
    exact (regular u).ge.trans ((Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _))
  obtain ⟨u⟩ := conn.nonempty
  by_cases h : u ∈ A
  · have ex : (G.neighborSet u).Nonempty := by
      by_contra empty
      have hreg := regular u
      rw [Set.not_nonempty_iff_eq_empty.mp empty, Set.ncard_empty] at hreg
      omega
    obtain ⟨v,hv⟩ := ex
    exact large v ((s u v hv).mp h)
  exact large u h

end VT73.Ten.Layers
