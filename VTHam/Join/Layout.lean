import VTHam.Join.Streams
import VTHam.Join.Insertion

/-! # The two local incidence tables from path unions and matching supports -/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph Chvatal Chvatal.SwitchPath
open scoped Classical

variable {V X Y : Type*} {G H : SimpleGraph V} {p : X → SwitchPath G}
    {q : Y → SwitchPath H} {O Z F P : Set V} {w : Stage V}

def sources (p : X → SwitchPath G) : Set V := Set.range fun i => (p i).src
def targets (p : X → SwitchPath G) : Set V := Set.range fun i => (p i).dst

/-- Three disjoint parts within a wider layer. Everything left over is
inserted twice. -/
structure Parts (Z A B C : Set V) : Prop where
  inside : A ∪ B ∪ C ⊆ Z
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C

def unused (Z A B C : Set V) : Set V := Z \ (A ∪ B ∪ C)

lemma mass_zero (v : V) : mass ∅ v = 0 := by simp [mass]

lemma mass_union {A B : Set V} (h : Disjoint A B) (v : V) :
    mass (A ∪ B) v = mass A v + mass B v := by
  by_cases ha : v ∈ A
  · simp [mass,ha,Set.disjoint_left.mp h ha]
  · simp [mass,ha]

lemma Parts.total {A B C : Set V} (h : Parts Z A B C) (v : V) :
    mass Z v = mass A v + mass B v + mass C v + mass (unused Z A B C) v := by
  have hc : Disjoint (A ∪ B) C := Set.disjoint_union_left.mpr ⟨h.ac,h.bc⟩
  rw [← mass_union h.ab,← mass_union hc]
  by_cases hv : v ∈ A ∪ B ∪ C
  · have hn : v ∉ unused Z A B C := fun e => e.2 hv
    simp [mass,hv,hn,h.inside hv]
  · have he : v ∈ unused Z A B C ↔ v ∈ Z := ⟨fun e => e.1,fun e => ⟨e,hv⟩⟩
    simp [mass,hv,he]

/-- p consists of the actual paths from the final subcolumn. The
ordinary cycles are covered by one default perfect matching. -/
structure OrdinaryData (w : Stage V) (p : X → SwitchPath G) (O F : Set V) : Prop where
  sep : SwitchPath.Separated p
  parts : Parts O (middle p) (targets p) F
  y : valency w.y = mass (sources p)
  ordinary : valency w.ordinary = mass O
  attach : w.attach = unionGraph p
  old : valency w.old = mass (targets p ∪ F)

def spare (p : X → SwitchPath G) (O F : Set V) := unused O (middle p) (targets p) F

/-- In A the free ordinary vertices are the tips. The specified pairs in
the gate layer are charged separately to the first receiver. -/
def OrdinaryData.first (h : OrdinaryData w p O F)
    (gate : w.gate = ⊥) (extend : w.extend = ⊥) (held : w.held = ⊥) :
    Placement w (spare p O F) F where
  source := sources p
  inside := middle p
  hit := targets p
  localTip := F
  extended := ∅
  further := ∅
  remoteTip := ∅
  fixed := ∅
  unusedO := spare p O F
  unusedG := ∅
  refY _ := congrFun h.y _
  refO v := by
    rw [h.ordinary,h.parts.total]
    rw [mass_zero,add_zero]
    rfl
  refG v := by simp [gate,valency,mass]
  first v := by rw [h.attach]; exact routes_degree p h.sep v
  cycle v := by rw [h.old,mass_union h.parts.bc]; simp [mass]
  second v := by simp [extend,valency,mass]
  held v := by simp [held,valency,mass]
  tips v := by simp [mass]
  unused v := by simp [mass]

/-- In B every free vertex is extended, with the last gate edge included
in the extension. Held pairs occupy exactly the remaining gate vertices. -/
def OrdinaryData.second (h : OrdinaryData w p O F)
    (sep : SwitchPath.Separated q) (source : sources q = F)
    (gate : valency w.gate = mass Z) (extend : w.extend = unionGraph q)
    (kept : valency w.held = mass P) (parts : Parts Z (middle q) (targets q) P)
    (off : Disjoint O Z) :
    Placement w (spare p O F ∪ spare q Z P) (targets q) where
  source := sources p
  inside := middle p
  hit := targets p
  localTip := ∅
  extended := F
  further := middle q
  remoteTip := targets q
  fixed := P
  unusedO := spare p O F
  unusedG := spare q Z P
  refY _ := congrFun h.y _
  refO v := by
    rw [h.ordinary,h.parts.total]
    rw [mass_zero,add_zero]
    rfl
  refG v := by rw [gate]; exact parts.total v
  first v := by rw [h.attach]; exact routes_degree p h.sep v
  cycle v := by rw [h.old,mass_union h.parts.bc]; simp [mass]
  second v := by rw [extend,← source]; exact routes_degree q sep v
  held v := congrFun kept v
  tips v := by simp [mass]
  unused v := mass_union (off.mono (fun _ h => h.1) (fun _ h => h.1)) v

end VTHam.Join.Cancel
