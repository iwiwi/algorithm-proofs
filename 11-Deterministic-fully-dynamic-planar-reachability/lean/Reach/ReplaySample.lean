module
public import Reach.ReplayCompact

@[expose] public section

/-! A shared copy of each local voltage computation and a single adjacency index per parity traversal. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Bay

abbrev Chart := Bool × Bits × (List Bool × List Bool) × Pair

def chart (S : Sheet) : Chart :=
  let P := borders S
  if splitFace S then (true,raw S,(gaps S false,gaps S true),P)
  else (false,.tip,([],[]),P)

def spot (D : Chart) (w : Row) :=
  if D.1 then
    let a := Words.switches (Tape.frame (take D.2.2.2))
      (fun b => if b then D.2.2.1.2 else D.2.2.1.1)
    value D.2.1 (edge w) ^^ (a (src w) ^^ a (dst w))
  else false

theorem spot_eq (S : Sheet) : spot (chart S) = sample S := by
  have e : (fun b => if b then gaps S true else gaps S false) = gaps S := by
    funext b; cases b <;> rfl
  funext t
  cases h : splitFace S <;>
    simp only [chart,h,spot,sample,Bay.measure,e,ite_true,ite_false,Bool.false_eq_true] <;> rfl

def check (v : List Contours.Arc) :=
  parity (wire v false) (wire v true) (v.map Prod.fst)

theorem check_eq (v : List Contours.Arc) : check v = eqns v := by
  simp only [check,parity,search_eq]; rfl

def equations (P D : Chart) (b : Bool) (S : Sheet) :=
  (S.filter keep).map fun t =>
    (src t,dst t,spot P t ^^ if b then spot D t else false)

theorem equations_eq (P S : Sheet) (b : Bool) :
    equations (chart P) (chart S) b S = Bay.equations P S b := by
  simp only [equations,spot_eq]; rfl

def clamp (P : Chart) (S : Sheet) : Clamp :=
  let D := chart S
  let l := equations P D false S
  let z := check l
  if passes l z then (false,z) else (true,check (equations P D true S))

theorem clamp_eq (P S : Sheet) : clamp (chart P) S = Bay.clamp P S := by
  simp only [clamp,equations_eq,check_eq]; rfl

open Rails

def inventory (N M : Tree Nat) (leaf : Bool) (R : Foil.Sheet) : Plan :=
  let L := slice N R
  let P := chart L
  ((seatsOf L),(strips N M leaf R).map fun t =>
     (t.1,src t,dst t,spot P t),
    if leaf then [] else (down R M).map fun i => (i,clamp P (Rails.sheet R.reverse M i)))

theorem inventory_eq (N M : Tree Nat) (leaf : Bool) (R : Foil.Sheet) :
    inventory N M leaf R = plan N M leaf R := by
  simp only [inventory,spot_eq,clamp_eq]
  rfl

end Reach.Replay
