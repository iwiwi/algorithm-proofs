module

public import Convolution.Probe

@[expose] public section
set_option autoImplicit false

/-!
The prefix join is indexed by the right mask outside the displacement
and the left mask inside it. A left record stores the left donor and
the receiver union. A right record stores the left part on displaced
positions and the right mask. We build each list by bounded scans.
-/

namespace MSSC

def rowLeft (D z : Mask) (p : Pair) : Pair := (cup (diff D z) p.1,z)
def rowRight (b : Mask) (p : Pair) : Pair := (p.1,b)
def allLeft (D : Mask) :=
  (cube D.length).flatMap fun z => (splits (diff z D)).map (rowLeft D z)
def allRight (D : Mask) :=
  (cube D.length).flatMap fun b => (splits (diff D b)).map (rowRight b)
def slotL (D : Mask) (p : Pair) := (meet D p.1,diff (diff p.2 p.1) D)
def slotR (D : Mask) (p : Pair) := (p.1,diff p.2 D)
def receiverUnion (D : Mask) (p : Pair) := cup (flip D p).1 p.2
def imageL (D : Mask) (p : Pair) : Pair := (p.1,receiverUnion D p)
def imageR (D : Mask) (p : Pair) : Pair := (meet D p.1,p.2)

theorem left_f (D : Mask) (f : Pair → Int) :
    total (allLeft (false::D)) f = total (allLeft D)
      (fun p => f (color false false p) + (f (color true true p) + f (color false true p))) := by
  simp [allLeft,cube_succ,total_add,splits,rowLeft,color]

theorem left_t (D : Mask) (f : Pair → Int) :
    total (allLeft (true::D)) f =
      total (allLeft D) (fun p => f (color true false p) + f (color false true p)) := by
  simp [allLeft,cube_succ,total_add,splits,rowLeft,color]

theorem right_f (D : Mask) (f : Pair → Int) :
    total (allRight (false::D)) f =
      total (allRight D) (fun p => f (color false false p) + f (color false true p)) := by
  simp [allRight,cube_succ,total_add,splits,rowRight,color]

theorem right_t (D : Mask) (f : Pair → Int) :
    total (allRight (true::D)) f = total (allRight D)
      (fun p => f (color true false p) + (f (color false false p) + f (color false true p))) := by
  simp [allRight,cube_succ,total_add,splits,rowRight,color,Int.add_assoc]

theorem paired_sum (D : Mask) (f : Pair → Pair → Int) :
    total (allLeft D) (fun a => total (allRight D) fun b =>
      if slotL D a = slotR D b then f a b else 0) =
    total (rows D.length) (fun p => f (imageL D p) (imageR D p)) := by
  induction D generalizing f with
  | nil => simp [allLeft,allRight,cube,draws,splits,slotL,slotR,meet,diff,rows_zero,
      imageL,imageR,receiverUnion,flip,bxor,rowLeft,rowRight,cup]
  | cons x D ih =>
    have h (a b c d : Bool) := ih fun u v => f (color a b u) (color c d v)
    cases x
    · rw [left_f,List.length_cons,total_rows_succ]
      simp only [right_f,total_add]
      erw [← h false false false false,← h true true false false,← h false true false true]
      simp [slotL,slotR,color]
    · rw [left_t,List.length_cons,total_rows_succ]
      simp only [right_t,total_add]
      erw [← h false true false false,← h true false true false,← h false true false true]
      simp [slotL,slotR,color]
      omega

end MSSC
