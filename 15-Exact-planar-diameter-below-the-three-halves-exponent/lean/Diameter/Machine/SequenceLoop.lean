module

public import Diameter.Machine.Basic
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

namespace Diameter.Machine

universe u v
variable {X : Type u} {Y : Type v}

def concatMap (f : X → Meter (List Y)) : List X → Meter (List Y)
  | [] => ⟨[],1⟩
  | x::xs =>
    let y := f x
    let z := concatMap f xs
    ⟨y.out ++ z.out,y.work+z.work+1⟩

realize_rec concatMap by
  intro X Y f xs U
  cases xs <;> simp [Safe,reserve] <;> omega

def mapFee (xs : List X) (m : X → Nat) := xs.length + sumOf m xs

theorem concatMap_spec (f : X → List Y) (m : X → Nat) (xs : List X) :
    let w := concatMap (fun x => ⟨f x,m x⟩) xs
    w.out = xs.flatMap f ∧ w.work = mapFee xs m+1 := by
  induction xs with
  | nil => simp [concatMap,mapFee]
  | cons x xs ih =>
    simp only [concatMap,ih.1,ih.2,List.flatMap_cons, mapFee,List.length_cons,sumOf_cons]
    exact ⟨trivial,by omega⟩

def across (p body : Code) :=
  Code.enter (.op .pair (.close body) (.op .pair p (.lit 0))) concatMap.machineCode

def mapRate (k l : Nat) := plus (k+4) (plus l (plus (concatMap.machineRate l) (concatMap.machineRate l)))

variable {A : Shape X} {B : Shape Y} {k l q : Nat} {p body : Code} {s : Word}
  {d : Bill} {xs : List X}

def OnItem (A : Shape X) (B : Shape Y) (k : Nat) (f : X → Y) (m : X → Nat)
    (l : Nat) (body : Code) (s : Word) := ∀ x v, A.atGrade k x v → ∀ self,
  Paid B (f x) l body (.pair v (.pair self s)) (m x) 0

theorem mapBound (k l q t r : Nat) (d : Bill) :
    1+(time k q d + 1 + 1)+1 + time r (t+1) 0 + 1 ≤
      time (plus (k+4) (plus l (plus r r))) (max q t) d := by
  have a := time.sum (k:=k+4) (w:=q) (d:=d) (l:=plus l (plus r r)) (q:=t) (b:=0)
  have b := time.up (d:=(0:Bill)) (plus.right l (plus r r)) (Nat.le_refl t)
  simp only [time,Bill.zero,Bill.add,allow] at *
  unfold plus at *
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
  omega

theorem Paid.flat (a : Paid A.list xs k p s q d) (B : Shape Y)
    (f : X → List Y) (m : X → Nat) (l : Nat) (body : Code)
    (g : OnItem A B.list k f m l body s) :
    Paid B.list (xs.flatMap f) (mapRate k l) (across p body) s (max q (mapFee xs m)) d := by
  intro h
  obtain ⟨v,r,e⟩ := a h
  let args := Word.pair (.proc body s) (.pair v (.int 0))
  let functor (x) : Meter (List Y) := ⟨f x,m x⟩
  have t := concatMap.machinePaid functor xs (A.atGrade k) (B.atGrade l) l args
    (fun x z a => ⟨_,_,rfl,g x z a _ rfl⟩) e rfl
  obtain ⟨y,run,post⟩ := t
  have spec := concatMap_spec f m xs
  change Runs _ _ _ (time _ (concatMap functor xs).work _) at run
  rw [show (concatMap functor xs).work = _ from spec.2] at run
  refine ⟨y,(Runs.enter (.op .close (.op r .lit)) run).more (mapBound ..),?_⟩
  apply B.list.up (Nat.le_trans (plus.left _ (plus (concatMap.machineRate l)
    (concatMap.machineRate l))) (plus.right (k+4) _))
  change B.list.atGrade l (concatMap functor xs).out y at post
  rwa [show (concatMap functor xs).out = _ from spec.1] at post

end Diameter.Machine
