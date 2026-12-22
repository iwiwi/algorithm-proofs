module
public meta import Planar.HTarget
meta section

/- Test fixtures for the actual bounded interpreter. These small commands
   are independent of the existence proof for the large program. -/
open Planar.SCPU Planar.SCPU.Heap

def requireTest (ok : Bool) (name : String) : IO Unit := do
  unless ok do throw (IO.userError name)

def getSome {α : Type} (x : Option α) : IO α := do
  match x with
  | some u => return u
  | none => throw (IO.userError "execution exhausted fuel")

def numbers : List Int :=
  [0,1,-1,2,-2,3,-3,7,-9,61,-64,1023,-1024,2^35+27,-2^37+5,2^127-1,-2^257+123]

def checkNumber (z : Int) : IO Unit := do
  let cap := 600
  let (s,i) := (Store.start cap).number z
  requireTest (i > 0 && i ≤ cap && s.read cap i == z) "integer round trip"
  let (t,j) := s.number z
  requireTest (j == i && t.todo.length == s.todo.length) "intern integer"
  let (u,k) := t.link i i
  requireTest (u.refs i == 2 && k != i && u.left k == i && u.right k == i) "double reference"
  let a := u.commit k cap
  requireTest (a.refs k == 1 && a.todo.isEmpty && a.read cap i == z) "root retention"
  let b := a.commit 0 cap
  requireTest (b.unused.length == cap && b.todo.isEmpty && b.refs i == 0 && b.refs k == 0)
    "shared children and stale tasks"
  let (v,w) := b.number z
  requireTest (v.read cap w == z && v.unused.length == t.unused.length) "recycle"

def checkMath (x y : Int) : IO Unit := do
  let cap := 1024
  let (s,i) := (Store.start cap).embed (.pair (.atom x) (.atom y))
  let expected : List (Calc × Int) := [
    (.add,x+y),(.sub,x-y),(.mul,x*y),(.div,x/y),(.rem,x%y),(.min,min x y),
    (.max,max x y),(.lt,if x < y then 1 else 0),(.eq,if x = y then 1 else 0)]
  for (f,val) in expected do
    let (t,j,time) ← getSome (execute cap (.op (.math f)) s i)
    requireTest (t.read cap j == val && time == s.fee cap i (.math f)) "arithmetic result"
    if j == 0 then requireTest (val == 0) "boolean false"

def addLeaves : Cmd :=
  let a : Cmd := .op .left
  let b : Cmd := .op .right
  let l : Cmd := .op .null
  let enter := Cmd.test (.op .record)
    (.both (.op .keep) (.both a (.both b l))) (.both (.op .keep) l)
  let leave := Cmd.test b
    (.seq (.both (.seq b a) (.seq b (.seq b a))) (.op (.math .add))) a
  .walk enter leave

def countLeaves : Cmd :=
  let descend := Cmd.test (.op .record)
    (.both (.op .null) (.both (.op .right) (.op .null))) (.both (.op .null) (.op .null))
  let ascend := Cmd.test (.op .right)
    (.seq (.both (.seq (.op .right) (.op .left)) (.op (.literal 1))) (.op (.math .add)))
    (.op (.literal 0))
  .walk descend ascend

def checkWalk : IO Unit := do
  let cap := 6000
  let mut x := Cell.nil
  let mut a := 0
  for z in numbers.take 10 do
    x := Cell.pair (.atom z) x
    a := a+z
  let (s,i) := (Store.start cap).embed (.pair x x)
  let (t,j,_) ← getSome (execute cap addLeaves s i)
  requireTest (t.read cap j == 2*a) "binary recursion"
  let (u,k,_) ← getSome (execute cap countLeaves s i)
  requireTest (u.read cap k == 11) "unary recursion"

def checkCalls : IO Unit := do
  let cap := 8192
  let init ← getSome (call cap (.op .keep) (Store.start cap) (.tape (.atom 0)) false)
  let mut s := init.heap
  let update := Cmd.seq (.both (.op .left) (.seq (.op .right) (.op .right))) (.op (.math .add))
  let mut sum := 0
  for v in List.range 40 do
    let w := (v*v)%17
    let a ← getSome (call cap update s (.pair v w) false)
    sum := sum+w
    let b ← getSome (call cap (.op .left) a.heap (.pair 0 0) true)
    requireTest (b.result == (sum : Int) && b.heap.root == a.heap.root) "call result"
    requireTest (a.cost ≤ cap && b.cost ≤ cap && b.heap.todo.isEmpty) s!"meter or collector {v} {a.cost} {b.cost} {b.heap.todo.length}"
    s := b.heap
  let endStore := s.commit 0 cap
  requireTest (endStore.unused.length == cap && endStore.todo.isEmpty) "leak"

public meta def main : IO Unit := do
  for z in numbers do checkNumber z
  for x in numbers.take 11 do
    for y in numbers.take 11 do checkMath x y
  checkWalk
  checkCalls
  IO.println s!"{numbers.length} signed chains, 1089 scalar operations, 2 traversals, 81 whole calls passed"
