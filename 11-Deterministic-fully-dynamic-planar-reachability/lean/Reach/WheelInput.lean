module
public import Reach.WheelKeys

@[expose] public section

/-! A single inverse table suffices to recognize the one- and two-dart stars and to handle both rim directions. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}

abbrev Needle := Nat × Nat × Nat
abbrev Needles := List Needle
def needle (f : Frame V F E) (x : Dart E) : Needle :=
  (f.rank x, f.rank (twin x), f.rank (f.r x))
def Written (f : Frame V F E) (D : Needles) :=
  ∀ a, a ∈ D ↔ ∃ x, needle f x = a
def prev (T : Tree Nat) (i : Nat) := (T.get i).getD 0
def index (D : Needles) := table (D.map fun a => (a.2.2,a.1))
def keep (i k b : Nat) := !(i == k) && (!(k == b) || decide (i < k))
def before (i k b : Nat) := !(i == b) && (!(k == b) || decide (b < i))
def after (i k b : Nat) := if before i k b then backward b else spoke i

variable {D : Needles}

theorem Written.read (w : Written f D) (x : Dart E) :
    prev (index D) (f.rank x) = f.rank (f.prev x) := by
  have g : (index D).get (f.rank x) = some (f.rank (f.prev x)) := by
    apply table_unique
    intro u
    constructor
    · intro h
      obtain ⟨a,m,l⟩ := List.mem_map.mp h
      obtain ⟨y,rfl⟩ := (w _).mp m
      have e : f.r y = x := f.distinct (congrArg Prod.fst l)
      rw [←e,f.next_prev]
      exact congrArg Prod.snd l
    rintro rfl
    exact List.mem_map.mpr ⟨_,(w _).mpr ⟨f.prev x,rfl⟩,Prod.ext (congrArg f.rank (f.pred x)) rfl⟩
  rw [prev,g,Option.getD_some]

theorem hit (f : Frame V F E) (x y : Dart E) : f.rank x = f.rank y ↔ x = y :=
  ⟨fun h => f.distinct h,congrArg _⟩

theorem double (f : Frame V F E) (x : Dart E) : f.r x = f.prev x ↔ f.r (f.r x) = x :=
  ⟨fun h => (congrArg _ h).trans (f.pred x),fun h => f.order.perm (h.trans (f.pred x).symm)⟩

theorem stays (f : Frame V F E) (x : Dart E) : x = f.prev x ↔ f.r x = x :=
  ⟨fun h => (congrArg _ h).trans (f.pred x),fun h => f.order.perm (h.trans (f.pred x).symm)⟩

theorem forward_test (f : Frame V F E) (x : Dart E) :
    keep (f.rank x) (f.rank (f.r x)) (f.rank (f.prev x)) = true ↔ f.keep x := by
  simp [keep,Frame.keep,hit,double,ne_comm]

theorem backward_test (f : Frame V F E) (x : Dart E) :
    before (f.rank x) (f.rank (f.r x)) (f.rank (f.prev x)) = true ↔ f.keep (f.prev x) := by
  simp [before,Frame.keep,hit,f.pred]

theorem arriving (f : Frame V F E) (x : Dart E) :
    after (f.rank x) (f.rank (f.r x)) (f.rank (f.prev x)) = name f (f.incoming x) := by
  rw [after,Frame.incoming]
  by_cases h : f.keep (f.prev x)
  · rw [ite_eq_left ((backward_test _ _).mpr h),dite_eq_left h]; rfl
  rw [ite_eq_right (mt (backward_test _ _).mp h),dite_eq_right h]; rfl

end Reach.Wheel
