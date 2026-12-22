import VTHam.Records.Split
import VTHam.Records.Count

/-!
Count input sets through a fixed labelled candidate. The first count
uses both endpoints at full cost and gives the region for the
orientation. The second one uses the cheaper of the two readings.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Records.Network

variable {V W : Type*} [Finite V] [Finite W] {N : Network V W}
    {R : V → V → Prop} {t C J m r : ℕ}

theorem ball_bound (x : V) (n : ℕ) (sym : ∀ ⦃x y⦄, R x y → R y x)
    (pos : 0 < C) (jump : 0 < J)
    (fixed : ∀ x, (N.fixed.neighborSet x).ncard ≤ C)
    (partners : ∀ x, {y | R x y}.ncard ≤ J)
    (degree : ∀ x, (N.inc x).ncard ≤ C) :
    (N.ball R x n).ncard ≤ (5*C)^n * J := by
  obtain ⟨D,hD⟩ := Direction.trivial N degree
  have h : D.Bounds R univ 1 C J := by
    exact ⟨by decide,pos,jump,fixed,partners,by simpa,by simpa⟩
  have inc : N.ball R x n ⊆ Prod.fst '' D.reports R univ x n 1 (56*n) := by
    rintro z ⟨a,j,U,p,ha,hj⟩
    obtain ⟨s,b,hf,_,he⟩ := D.both p sym
    have := p.length
    refine ⟨(z,U),⟨?_,a,j,s,hf,ha,hj,by omega⟩,rfl⟩
    exact fun i _ ↦ ⟨Set.mem_univ _,Set.mem_univ _⟩
  have bound := Direction.total h n x 1 (56*n)
  simp only [one_pow,pow_one,mul_one] at bound
  exact (Set.ncard_le_ncard inc).trans (le_trans Set.ncard_image_le bound)

/-- The test depends only on the set of inputs. Different orders of
a walk and its two directions give the very same test. -/
def Bad (N : Network V W) (R : V → V → Prop) (U : Set W) : Prop :=
  ∃ x y n, R y x ∧ N.Trace (fun _ _ ↦ False) x y n 0 U ∧ n ≤ 3*U.ncard

def atInput (N : Network V W) (R : V → V → Prop) (w : W) (r : ℕ) : Set (Set W) :=
  {U | w ∈ U ∧ U.ncard = r ∧ N.Bad R U}

theorem rooted {w : W} {U : Set W} (h : U ∈ N.atInput R w r) :
    ∃ n ≤ 3*r+1, N.Trace R (N.src w) (N.src w) n 1 U := by
  obtain ⟨hw,hr,x,y,n,ret,p,hn⟩ := h
  have run : N.Trace R x y n 0 U := p.change_relation rfl
  have loop := run.append (Trace.leap ret) (Set.disjoint_empty _)
  rw [Set.union_empty] at loop
  exact ⟨_,by omega,loop.rotate hw⟩

def factor (C : ℕ) := (5*C)^4 * 2

theorem record_count (w : W) (hr : 0 < r)
    (sym : ∀ ⦃x y⦄, R x y → R y x)
    (ht : 0 < t) (hc : 0 < C)
    (fixed : ∀ x, (N.fixed.neighborSet x).ncard ≤ C)
    (partners : ∀ x, {y | R x y}.ncard ≤ 2^r)
    (degree : ∀ x, (N.inc x).ncard ≤ C*t^32)
    (sparse : ∀ Z : Set V, Z.ncard ≤ m → (N.internal Z).ncard ≤ (C*t^24)*Z.ncard)
    (room : (5*(C*t^32))^(3*r+1) * 2^r ≤ m) :
    (N.atInput R w r).ncard ≤ (factor C * t^28)^r := by
  let Z := N.ball R (N.src w) (3*r+1)
  have hZ : Z.ncard ≤ m := by
    apply le_trans _ room
    exact ball_bound _ _ sym (by positivity) (by positivity)
      (fun x ↦ (fixed x).trans (Nat.le_mul_of_pos_right _ (by positivity))) partners degree
  obtain ⟨D,sd⟩ := orient (N := N) (Z := Z) (d := C*t^24)
    (fun T sub ↦ sparse T ((Set.ncard_le_ncard sub).trans hZ))
  have h : D.Bounds R Z t C (2^r) := ⟨ht,hc,by positivity,fixed,partners,sd,degree⟩
  have sub : N.atInput R w r ⊆ Prod.snd '' D.reports R Z (N.src w) (3*r+1) 1 (28*r) := by
    intro U hU
    obtain ⟨n,hn,p⟩ := rooted hU
    obtain ⟨a,ha,q⟩ := D.cheap p sym
    rw [hU.2.1] at ha
    exact ⟨(N.src w,U),⟨p.inside hn le_rfl,n,1,a,q,hn,le_rfl,ha⟩,rfl⟩
  have bound := Direction.total h (3*r+1) (N.src w) 1 (28*r)
  rw [pow_one] at bound
  refine (Set.ncard_le_ncard sub).trans (le_trans Set.ncard_image_le (bound.trans ?_))
  unfold factor
  rw [mul_pow ((5*C)^4 * 2), mul_pow ((5*C)^4), ← pow_mul, ← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by positivity) (by omega)))

end VTHam.Records.Network
