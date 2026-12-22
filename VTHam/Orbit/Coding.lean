import VTHam.Orbit.Fair
import VTHam.Orbit.Decode
import VTHam.Orbit.Fresh

/-!
An injection rather than conditional probabilities. Fix a queried name c.
The code records the length, an occurrence of c, the vertex at that
occurrence, the other endpoint number and the modified bit string.
-/
noncomputable section
open scoped Classical

namespace VTHam.Orbit

variable {X C : Type*} {S : System X C} {a K L j h D : ℕ} {c : C}

/-- Uniform assumptions used to encode the bad events. -/
structure Plan (S : System X C) (a j L h D : ℕ) where
  ha : 0 < a
  short : S.Short a j
  dense : S.Dense L
  room : a + h * (L+a) ≤ j
  no : Numbering S D

namespace Plan
open System
variable (P : Plan S a j L h D)

abbrev Hit (S : System X C) (a K : ℕ) (c : C) :=
  {e : S.Event a K // c ∈ e.scope}

abbrev Point (S : System X C) (a K : ℕ) (c : C) :=
  Incidents (Event.bad (S := S) (a := a) (K := K)) Event.scope c

def atStep (z : Hit S a K c) : ℕ :=
  (z.val.in_scope.mp z.property).1.choose

theorem where_hit (z : Hit S a K c) :
    atStep z < z.val.m ∧ z.val.read (atStep z) = c :=
  (z.val.in_scope.mp z.property).1.choose_spec

def mask (z : Hit S a K c) : z.val.Fresh (hidden z.val.m (atStep z) j) j h := by
  have hl := z.val.long P.short P.ha
  apply Classical.choice
  apply z.val.fresh P.dense P.room
  unfold hidden
  split <;> omega

abbrev Tag (C : Type*) (K D : ℕ) :=
  Fin (K+1) × Fin K × Fin D × Fin D × (C → Bool)

def encode (s : Point S a K c × (Fin h → Bool)) : Tag C K D :=
  let z := s.1.1
  let e := z.val
  let i := atStep z
  (⟨e.m, Nat.lt_succ_of_le e.high⟩, ⟨i,(where_hit z).1.trans_le e.high⟩,
    P.no.code (e.x i), P.no.code (e.x (other e.m i j)), (P.mask z).paint s.1.2 s.2)

theorem one_to_one : Function.Injective (P.encode (K := K) (c := c)) := by
  rintro ⟨⟨z,w⟩,b⟩ ⟨⟨z',w'⟩,b'⟩ eq
  simp only [encode, Prod.mk.injEq, Fin.mk.injEq] at eq
  obtain ⟨hm,hi,ha,hb,hp⟩ := eq
  have hv : z.val.x (atStep z) = z'.val.x (atStep z') :=
    P.no.recover ((where_hit z).2.trans (where_hit z').2.symm) ha
  have hz : z = z' := by
    apply Subtype.ext
    apply z.val.decode (u := (P.mask z).paint w b) P.short P.ha P.no hm
      (where_hit z).1
    · rw [hv,hi]
    · simpa only [hi] using hb
    · exact (P.mask z).preserve w b
    · rw [hp,hi]
      exact (P.mask z').preserve w' b'
  subst z'
  obtain ⟨rfl,rfl⟩ := (P.mask z).decode hp
  rfl

include P
theorem bound [Finite C] (c : C)
    (large : 8*K * ((K+1)*K*D*D) ≤ 2^h) :
    8*K * Nat.card (Point S a K c) ≤ Nat.card (C → Bool) := by
  have card := Nat.card_le_card_of_injective _ (P.one_to_one (K := K) (c := c))
  have pb : Nat.card (Fin h → Bool) = 2^h := by
    simp [Nat.card_eq_fintype_card]
  have aux : Nat.card (Point S a K c) * 2^h ≤
      ((K+1)*K*D*D) * Nat.card (C → Bool) := by
    simpa only [Tag, Nat.card_prod, Nat.card_fin, pb, Nat.mul_assoc] using card
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^h by positivity)
  calc
    _ = 8*K * (Nat.card (Point S a K c) * 2^h) := by ring
    _ ≤ 8*K * (((K+1)*K*D*D) * Nat.card (C → Bool)) := Nat.mul_le_mul_left _ aux
    _ = Nat.card (C → Bool) * (8*K * ((K+1)*K*D*D)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ large

theorem choose [Finite C] [Finite X] (hk : 0 < K) (hh : 0 < h)
    (large : 8*K * ((K+1)*K*D*D) ≤ 2^h) :
    ∃ u, ∀ e : S.Event a K, u ∉ e.bad := by
  refine avoid_by_count hk Event.bad Event.scope ?_ ?_ Event.scope_card (fun c ↦ P.bound c large)
  · intro e u v he
    exact ⟨fun hu ↦ e.change hu he, fun hv ↦ e.change hv (fun c h ↦ (he c h).symm)⟩
  · intro e
    have hl := e.long P.short P.ha
    obtain ⟨f⟩ := e.fresh P.dense P.room (d := 0) (by omega)
    exact ⟨_, f.inside ⟨0,hh⟩⟩

end Plan
end VTHam.Orbit
