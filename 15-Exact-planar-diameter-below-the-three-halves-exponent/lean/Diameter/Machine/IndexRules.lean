module

public import Diameter.Machine.MapRules
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

namespace Diameter.Machine

universe u v

variable {X : Type u} {Y : Type v} {A : Shape X} {B : Shape Y} {x : X}
  {k l q i n : Nat} {p body : Code} {s : Word} {d : Bill} {xs : List X}

theorem Paid.freeMap {y : Y} (a : Paid B y k p s (max q (mapFee xs (fun _ => 0))) d) :
    Paid B y k p s (max q xs.length) d := by rwa [mapFree] at a

theorem Rows.ofMap {xs : List X} {ys : List Word} {R : Y → Word → Prop} {f : X → Y}
    (a : Rows R (xs.map f) ys) : Rows (fun x => R (f x)) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases a
    exact .nil
  | cons x xs ih =>
    cases a with
    | cons h t => exact .cons h (ih t)

theorem Paid.attach (a : Paid A.list xs k p s q d) :
    Paid (A.sub (· ∈ xs)).list xs.attach k p s q d := by
  apply a.retag
  intro v m
  apply Rows.ofMap (f:=Subtype.val) (R:=A.atGrade k)
  simpa using (show Rows (A.atGrade k) xs v.list from m)

theorem sequence (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem Paid.enumerate (a : Paid .nat n k p s q d) :
    Paid (Shape.fin n).list (List.finRange n) (k+2) (.op .range p (.lit 0)) s q d := by
  apply a.range.retag
  intro v m
  apply Rows.ofMap (f:=Fin.val) (R:=Shape.nat.atGrade (k+2))
  rw [sequence]
  exact m

theorem Paid.ofFn (f : Fin n → X)
    (a : Paid A.list ((List.finRange n).map f) k p s q d) :
    Paid A.list (List.ofFn f) k p s q d := by
  have e : (List.finRange n).map f = List.ofFn f := by apply List.ext_getElem <;> simp
  rwa [e] at a

theorem Paid.head (a : Paid A.list xs k p s q d) :
    Paid A.option xs.head? (plus k 0+20) (.bind p (.bind (.enter (.op .right .env (.lit 0)) (.lit 0))
      (.branch (.op .lt (.slot 0) (.op .size (.slot 1) (.lit 0)))
        (.op .pair (.lit 1) (.op .get (.slot 1) (.slot 0))) (.lit 0)))) s q d := by
  have t := a.getOpt (number s 0)
  rw [Nat.max_zero,Bill.right,← List.head?_eq_getElem?] at t
  exact t

theorem Paid.isEmpty (a : Paid A.list xs k p s q d) :
    Paid .bool xs.isEmpty (k+2+2) (.op .eq (.op .size p (.lit 0)) (.lit 0)) s q d := by
  apply un _ a.length
  intro v m
  change v = Word.number xs.length at m
  subst v
  cases xs with
  | nil => rfl
  | cons x xs =>
    change Word.bit (decide ((↑(xs.length+1 : Nat) : Int) = 0)) = Word.bit false
    simp [show (xs.length : Int)+1 ≠ 0 by omega]

theorem firstHit (xs : List X) (f : X → Bool) :
    (xs.filter f).head? = xs.find? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [List.find?,h,ih]

theorem Paid.hit (f : X → Bool) (xs : List X)
    (a : Paid A.option (xs.filter f).head? k p s q d) :
    Paid A.option (xs.find? f) k p s q d := by rwa [firstHit] at a

theorem anyOne (xs : List X) (f : X → Bool) :
    (!(xs.filter f).isEmpty) = xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

theorem every (xs : List X) (f : X → Bool) :
    (xs.filter (fun x => !f x)).isEmpty = xs.all f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

theorem Paid.any (f : X → Bool) (xs : List X)
    (a : Paid .bool (!(xs.filter f).isEmpty) k p s q d) :
    Paid .bool (xs.any f) k p s q d := by rwa [anyOne] at a

theorem Paid.all (f : X → Bool) (xs : List X)
    (a : Paid .bool (xs.filter (fun x => !f x)).isEmpty k p s q d) :
    Paid .bool (xs.all f) k p s q d := by rwa [every] at a

end Diameter.Machine
