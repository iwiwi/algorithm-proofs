module
public import Reach.WheelInput

@[expose] public section

/-! The three numerical records emitted by one input dart, including the exceptional rotations at degrees one and two. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}

def radial (i m k b : Nat) : Foil.Row :=
  (spoke i,spoke m,if keep i k b then forward i else after i k b,i,m,rod i m)
def along (i k b : Nat) : Foil.Row := (forward i,backward i,after i k b,i,k,forward i)
def back (i k : Nat) : Foil.Row := (backward i,forward i,spoke k,k,i,forward i)

def emit (T : Tree Nat) (a : Needle) : Foil.Sheet :=
  let i := a.1
  let m := a.2.1
  let k := a.2.2
  let b := prev T i
  radial i m k b :: if keep i k b then [along i k b,back i k] else []
def draw (D : Needles) : Foil.Sheet := D.flatMap (emit (index D))

noncomputable def actual (f : Frame V F E) :=
  Foil.form f.ends f.rot (label f) f.rank (name f)

theorem radial_rotate (f : Frame V F E) (x : Dart E) :
    (if keep (f.rank x) (f.rank (f.r x)) (f.rank (f.prev x))
      then forward (f.rank x) else after (f.rank x) (f.rank (f.r x)) (f.rank (f.prev x))) =
    name f (f.rot (f.rad x)) := by
  rw [f.rotate,arriving]
  by_cases h : f.keep x
  · rw [ite_eq_left ((forward_test _ _).mpr h),dite_eq_left h]; rfl
  rw [ite_eq_right (mt (forward_test _ _).mp h),dite_eq_right h]

theorem radial_form (f : Frame V F E) (x : Dart E) :
    radial (f.rank x) (f.rank (twin x)) (f.rank (f.r x)) (f.rank (f.prev x)) =
      actual f (f.rad x) := by
  have e : twin (f.rad x) = f.rad (twin x) := rfl
  rw [actual,Foil.form,e,f.site_rad,f.site_rad,label_at,radial,radial_rotate]
  rfl

theorem along_form (f : Frame V F E) (z : f.Rim) :
    along (f.rank z.val) (f.rank (f.r z.val)) (f.rank (f.prev z.val)) =
      actual f (f.front z) := by
  rw [along,arriving]
  rfl

theorem back_form (f : Frame V F E) (z : f.Rim) :
    back (f.rank z.val) (f.rank (f.r z.val)) = actual f (f.back z) := rfl

variable {D : Needles}
namespace Written
variable (w : Written f D)
include w
theorem skip (m : ¬f.keep x) :
    emit (index D) (needle f x) = [actual f (f.rad x)] := by
  simp only [emit,needle,w.read,radial_form,ite_eq_right (mt (forward_test _ _).mp m)]

theorem both (z : f.Rim) :
    emit (index D) (needle f z.val) =
      [actual f (f.rad z.val),actual f (f.front z),actual f (f.back z)] := by
  simp only [emit,needle,w.read,radial_form,ite_eq_left ((forward_test _ _).mpr z.property),
    along_form,back_form]
end Written

end Reach.Wheel
