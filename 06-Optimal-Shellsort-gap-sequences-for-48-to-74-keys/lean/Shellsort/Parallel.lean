module

public import Shellsort.Pass
public import Shellsort.Planes

/-!
# Many independent insertion sorts in the kernel

Every bit position follows one execution of the algorithm in the statement.
The packed implementation makes a fixed number of steps. After each lane's
first stopping comparison the remaining steps in that lane cost zero.
-/

@[expose] public section
namespace Shellsort.Parallel
open Planes

structure Key where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def Key.cols (x : Key) : Word := [x.a,x.b,x.c,x.d,x.e,x.f]
def readKey (i : Nat) (x : Key) : Nat := val i x.cols
def zeroKey : Key := ⟨0,0,0,0,0,0⟩
@[simp] theorem read_zeroKey (i : Nat) : readKey i zeroKey = 0 := by
  simp [readKey,Key.cols,zeroKey,val]
abbrev Row := List Key
def readRow (i : Nat) (xs : Row) := xs.map (readKey i)

def select (d : Nat) (x y : Key) : Key :=
  ⟨mux d x.a y.a, mux d x.b y.b, mux d x.c y.c,
   mux d x.d y.d, mux d x.e y.e, mux d x.f y.f⟩

def selectRow (d : Nat) (x y : Row) : Row := x.zipWith (select d) y

@[simp] theorem read_select (i d : Nat) (x y : Key) :
    readKey i (select d x y) = if bit i d then readKey i x else readKey i y := by
  cases hd : bit i d <;> simp [readKey,Key.cols,select,val,hd]

theorem read_selectRow (i d : Nat) (x y : Row) (h : x.length = y.length) :
    readRow i (selectRow d x y) = if bit i d then readRow i x else readRow i y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [selectRow,readRow]
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      change readKey i (select d a b) :: readRow i (selectRow d x y) = _
      rw [read_select,ih y (Nat.succ.inj h)]
      cases bit i d <;> rfl

def different (x y : Key) : Nat :=
  (x.a ^^^ y.a) ||| (x.b ^^^ y.b) ||| (x.c ^^^ y.c) |||
  (x.d ^^^ y.d) ||| (x.e ^^^ y.e) ||| (x.f ^^^ y.f)

theorem same_key {i : Nat} {x y : Key} (h : bit i (different x y) = false) :
    readKey i x = readKey i y := by
  simp [different] at h
  simp only [readKey,Key.cols,val]
  simp_all

def changed : Row → Row → Nat
  | x::xs, y::ys => different x y ||| changed xs ys
  | _, _ => 0

theorem same_row {i : Nat} {x y : Row} (h : bit i (changed x y) = false)
    (hl : x.length = y.length) : readRow i x = readRow i y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      simp [changed] at h
      change readKey i a :: readRow i x = readKey i b :: readRow i y
      rw [same_key h.1, ih h.2 (Nat.succ.inj hl)]

/-- Compare the inserted key with successive predecessors while enabled.
Swap the two inputs for the next recursive call when the scan ends. -/
def insertAll (x : Key) : Row → Nat → Row × Word
  | [], _ => ([x],[])
  | y::ys, active =>
    let swap := active &&& gt y.cols x.cols 0
    let p := insertAll (select swap x y) ys swap
    (select swap y x :: p.1, active :: p.2)

theorem insertAll_read (i : Nat) (x : Key) (ys : Row) (d : Nat) :
    (readRow i (insertAll x ys d).1,pop i (insertAll x ys d).2) =
      if bit i d then back (readKey i x) (readRow i ys)
      else (readKey i x :: readRow i ys,0) := by
  induction ys generalizing x d with
  | nil => cases bit i d <;> rfl
  | cons y ys ih =>
    let s := d &&& gt y.cols x.cols 0
    let p := insertAll (select s x y) ys s
    have hb := ih (select s x y) s
    have he : bit i s = (bit i d && decide (readKey i x < readKey i y)) := by
      simp only [s,bit_and]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [gt_true i 0 y.cols x.cols rfl]
      simp [readKey]
      exact ⟨fun t => decide_eq_true t,fun t => of_decide_eq_true t⟩
    rw [read_select,he] at hb
    change (readKey i (select s y x) :: readRow i p.1,(bit i d).toNat + pop i p.2) =
      if bit i d then back (readKey i x) (readKey i y :: readRow i ys)
      else (readKey i x :: readKey i y :: readRow i ys,0)
    change (readRow i p.1,pop i p.2) = _ at hb
    rw [read_select,he]
    have h₁ := congrArg Prod.fst hb
    have h₂ := congrArg Prod.snd hb
    cases hd : bit i d <;> by_cases hc : readKey i y > readKey i x <;>
      simp [hd,back,
        hc,GT.gt,Nat.add_comm] at h₁ h₂ ⊢ <;> simp_all [GT.gt]

def chainAll (d : Nat) (xs : Row) : Row × Word :=
  let s := xs.foldl (fun state x =>
    let p := insertAll x state.1 d
    (p.1,p.2 ++ state.2)) (([] : Row),([] : Word))
  (s.1.reverse,s.2)

theorem chainAll_read (i d : Nat) (hd : bit i d = true) (xs : Row) :
    (readRow i (chainAll d xs).1,pop i (chainAll d xs).2) = chain (readRow i xs) := by
  let f := fun (s : Row × Word) (x : Key) =>
    ((insertAll x s.1 d).1,(insertAll x s.1 d).2 ++ s.2)
  let g := fun (s : List Nat × Nat) (x : Nat) =>
    ((back x s.1).1,s.2 + (back x s.1).2)
  let ev := fun (s : Row × Word) => (readRow i s.1,pop i s.2)
  have law (s : Row × Word) (x : Key) : ev (f s x) = g (ev s) (readKey i x) := by
    have h := insertAll_read i x s.1 d
    simp only [hd, ↓reduceIte] at h
    simp only [ev,f,g,pop_append]
    rw [Nat.add_comm (pop i (insertAll _ _ _).2)]
    exact congrArg (fun p : List Nat × Nat => (p.1, pop i s.2 + p.2)) h
  have aux (l : Row) (s : Row × Word) :
      ev (l.foldl f s) = (readRow i l).foldl g (ev s) := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => exact (ih (f s a)).trans (by rw [law]; rfl)
  have h := aux xs ([],[])
  change (readRow i (xs.foldl f ([],[])).1.reverse, pop i (xs.foldl f ([],[])).2) = _
  rw [readRow, List.map_reverse]
  exact congrArg (fun p : List Nat × Nat => (p.1.reverse,p.2)) h

def strideAll (xs : Row) (h r : Nat) : Row :=
  (positions xs.length h r).map fun j => xs[j]?.getD zeroKey

theorem strideAll_read (i : Nat) (xs : Row) (h r : Nat) :
    readRow i (strideAll xs h r) = stride (readRow i xs) h r := by
  simp only [readRow,strideAll,stride,List.map_map,List.length_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,List.getElem?_map]
  cases xs[j]? <;> simp

def passAll (d : Nat) (xs : Row) (h : Nat) : Row × Word :=
  let rows := (List.range h).map fun r => chainAll d (strideAll xs h r)
  let ys := (List.range xs.length).map fun j =>
    ((rows[j % h]?.getD ([],[])).1[j / h]?).getD zeroKey
  (ys,rows.flatMap Prod.snd)

@[simp] theorem passAll_length (d : Nat) (xs : Row) (h : Nat) :
    (passAll d xs h).1.length = xs.length := by simp [passAll]

theorem passAll_read (i d : Nat) (hd : bit i d = true) (xs : Row) (h : Nat) :
    (readRow i (passAll d xs h).1, pop i (passAll d xs h).2) = pass (readRow i xs) h := by
  let rows := (List.range h).map (fun r => chainAll d (strideAll xs h r))
  let evalRow := fun (x : Row × Word) => (readRow i x.1, pop i x.2)
  have same : rows.map evalRow =
      (List.range h).map (fun r => chain (stride (readRow i xs) h r)) := by
    rw [show rows = _ from rfl,List.map_map]
    apply List.map_congr_left
    intro r _
    exact (chainAll_read i d hd _).trans (congrArg chain (strideAll_read _ _ _ _))
  unfold pass
  rw [← same]
  apply Prod.ext
  · change ((List.range xs.length).map _).map (readKey i) =
      (List.range (readRow i xs).length).map _
    rw [List.map_map,show (readRow i xs).length = xs.length by simp [readRow]]
    apply List.map_congr_left
    intro j _
    change readKey i (((rows[j % h]?.getD ([],[])).1[j / h]?).getD zeroKey) =
      ((((rows.map evalRow)[j % h]?.getD ([],0)).1[j / h]?).getD 0)
    rw [List.getElem?_map (f:=evalRow)]
    cases rows[j % h]? with
    | none => simp
    | some p =>
      change readKey i (p.1[j/h]?.getD zeroKey) = ((p.1.map (readKey i))[j/h]?.getD 0)
      rw [List.getElem?_map]
      cases p.1[j/h]? <;> simp
  · change pop i (rows.flatMap Prod.snd) = ((rows.map evalRow).map Prod.snd).sum
    have aux (l : List (Row × Word)) :
        pop i (l.flatMap Prod.snd) = ((l.map evalRow).map Prod.snd).sum := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.flatMap_cons,pop_append,ih]
        rfl
    exact aux _

end Shellsort.Parallel
