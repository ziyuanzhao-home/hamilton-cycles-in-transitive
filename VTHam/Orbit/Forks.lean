import VTHam.Orbit.Chain

/-!
Two possible walks have the same ends. After a divergence, consider
the first common link, taking the sum of the two positions as the
quantity minimized. If its orientations differ, cross this link once
to close the two branches.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Orbit.Links

variable {X C : Type*} {S : System X C} {A : Links S}
  {u v : C → Bool} {x y : ℕ → X} {a j n r s t : ℕ}

lemma branch (run : S.Follows u x n) (cl : A.Clean x (n+1)) (hr : r < s) (hs : s ≤ n) :
    A.Chain (A.D (x r)) (x s) (s-(r+1)) (s-r) (A.keys x (r+1) s) := by
  have cl' : A.Clean x s := fun i k h h' ↦ cl i k h (by omega)
  have b := (A.forward_turn run r (by omega)).join (segment run cl' hr hs) (empty_disjoint _)
  simpa only [zero_add, Set.empty_union, show 1 + (s-(r+1)) = s-r by omega] using b

lemma first_crossing (A : Links S) (x y : ℕ → X) (hr : r < n) (last : x n = y n) :
    ∃ s t, r < s ∧ s ≤ n ∧ r < t ∧ t ≤ n ∧ A.key (x s) = A.key (y t) ∧
      Disjoint (A.keys x (r+1) s) (A.keys y (r+1) t) := by
  let P (b : ℕ) := ∃ s t, r < s ∧ s ≤ n ∧ r < t ∧ t ≤ n ∧
    A.key (x s) = A.key (y t) ∧ s+t = b
  have hp : ∃ b, P b := ⟨n+n,n,n,hr,le_rfl,hr,le_rfl,congrArg A.key last,rfl⟩
  obtain ⟨s,t,rs,sn,rt,tn,eq,hb⟩ := Nat.find_spec hp
  refine ⟨s,t,rs,sn,rt,tn,eq,Set.disjoint_left.mpr ?_⟩
  rintro z ⟨p,hp₁,hp₂,he⟩ ⟨q,hq₁,hq₂,hf⟩
  have lt : p+q < Nat.find hp := by omega
  exact Nat.find_min hp lt ⟨p,q,hp₁,by omega,hq₁,by omega,he.trans hf.symm,rfl⟩

theorem unique (safe : A.Safe a j) (h : S.Follows u x n) (h' : S.Follows v y n)
    (hn : n ≤ 2*j) (start : x 0 = y 0) (last : x n = y n) : ∀ r ≤ n, x r = y r := by
  have cx := simple safe h (by omega)
  have cy := simple safe h' (by omega)
  intro r hr
  induction r with
  | zero => exact start
  | succ r ih =>
    have same := ih (by omega)
    obtain ⟨s,t,rs,sn,rt,tn,eq,apart⟩ := A.first_crossing x y hr last
    have left := branch h cx rs sn
    have right := branch h' cy rt tn
    rw [← same] at right
    rcases A.equal_keys eq with meet | meet
    · by_cases e : s = r+1 ∧ t = r+1
      · rwa [e.1, e.2] at meet
      · rw [meet] at left
        exact (safe.open_end (left.join right.rev apart) (by omega) (by omega) (by omega)).elim
    · have fresh₁ : A.key (x s) ∉ A.keys x (r+1) s := by
        rintro ⟨p,_,hp,e⟩
        exact cx _ _ hp (by omega) e
      have fresh₂ : A.key (x s) ∉ A.keys y (r+1) t := by
        rintro ⟨q,_,hq,e⟩
        exact cy _ _ hq (by omega) (e.trans eq)
      have ext := left.join (Chain.link (A := A) _) (Set.disjoint_singleton_right.mpr fresh₁)
      rw [meet] at ext
      have p := ext.join right.rev
        (Set.disjoint_union_left.mpr ⟨apart, Set.disjoint_singleton_left.mpr fresh₂⟩)
      exact (safe.open_end p (by omega) (by omega) (by omega)).elim

lemma repeats (safe : A.Safe a j) (h : S.Follows u x n)
    (pos : 0 < n) (hn : n ≤ 2*j) (eq : S.name (x 0) = S.name (x n)) :
    n < a ∧ S.ordinary (S.name (x 0)) := by
  have cx := simple safe h (by omega)
  have cl : A.Clean x n := fun i k lt lo ↦ cx i k lt (by omega)
  have path := (segment h cl (show 1 ≤ n from pos) le_rfl).join
    (Chain.link (A := A) _) (Set.disjoint_singleton_right.mpr (cx.end_fresh _))
  have fst : A.label (x 1) = S.name (x 0) := by
    rw [← h 0 pos, A.label_end]
  have last : A.label (x 1) = A.label (A.D (x n)) := by rw [fst, A.label_start, eq]
  have good := safe.end_labels path (by omega) (by omega) (by omega) last
  rw [fst, show n-1+1=n by omega] at good
  exact good

/-- The deterministic part of the long cycle lemma. -/
theorem to_short (safe : A.Safe a j) : S.Short a j where
  unique h k := unique safe h k (by omega)
  local_repeat := fun h hp hn he ↦ repeats safe h hp hn he

end VTHam.Orbit.Links
