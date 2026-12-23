module
public import Solution
meta import Solution
import Std.Data.TreeMap
import Lean.Util.ShareCommon
meta import Lean.Util.ShareCommon

/-! Optional diagnostic tool, outside the Solution import closure.
Write a postorder table of instructions. Reuse a line when the same
subtree occurs twice. The proof concerns the original programs. -/

open Two Two.Machine

deriving instance Ord for Op
deriving instance DecidableEq, Ord for Code

def quick (a b : Code) : Decidable (a=b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .both f g, .both u v | .seq f g, .seq u v =>
      letI := quick f u
      letI := quick g v
      decidable_of_iff (f=u ∧ g=v) (by simp)
    | .branch t f g, .branch s u v =>
      letI := quick t s
      letI := quick f u
      letI := quick g v
      decidable_of_iff (t=s ∧ f=u ∧ g=v) (by simp)
    | .loop f, .loop g =>
      letI := quick f g
      decidable_of_iff (f=g) (by simp)
    | .fork t f c g, .fork s u d v | .path t f c g, .path s u d v =>
      letI := quick t s
      letI := quick f u
      letI := quick c d
      letI := quick g v
      decidable_of_iff (t=s ∧ f=u ∧ c=d ∧ g=v) (by simp)
    | a,b => inferInstance

def codeOrder (a b : Code) : Ordering :=
  if @decide _ (quick a b) then .eq else
  match a,b with
  | .both f g, .both u v | .seq f g, .seq u v =>
    (codeOrder f u).then (codeOrder g v)
  | .branch t f g, .branch s u v =>
    (codeOrder t s).then ((codeOrder f u).then (codeOrder g v))
  | .loop f, .loop g => codeOrder f g
  | .fork t f c g, .fork s u d v | .path t f c g, .path s u d v =>
    (codeOrder t s).then ((codeOrder f u).then ((codeOrder c d).then (codeOrder g v)))
  | _, _ => compare a b

structure Index where
  ids : Std.TreeMap Code Nat codeOrder := {}
  lines : Array String := #[]

def nameOp : Op → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .rem => "rem"
  | .le => "le"

def save (a : Code) : StateM Index Nat := do
  if let some i := (← get).ids.get? a then return i
  let line ← match a with
    | .copy => pure "copy"
    | .nil => pure "nil"
    | .lit z => pure s!"lit {z}"
    | .left => pure "left"
    | .right => pure "right"
    | .null => pure "null"
    | .order => pure "order"
    | .math op => pure <| nameOp op
    | .empty => pure "empty"
    | .get => pure "get"
    | .set => pure "set"
    | .seek true => pure "prev"
    | .seek false => pure "next"
    | .both f g => pure s!"both {← save f} {← save g}"
    | .seq f g => pure s!"seq {← save f} {← save g}"
    | .branch t f g => pure s!"branch {← save t} {← save f} {← save g}"
    | .loop f => pure s!"loop {← save f}"
    | .fork t f c g => pure s!"fork {← save t} {← save f} {← save c} {← save g}"
    | .path t f c g => pure s!"path {← save t} {← save f} {← save c} {← save g}"
  let i := (← get).lines.size
  modify fun s => ⟨s.ids.insert a i,s.lines.push line⟩
  return i

/-- Execute a tiny instance directly in the verified interpreter.
Include input, count and list delivery in the two work figures. -/
def emptyRun : IO Unit := do
  let some s := Ordered.Driver.drive (α := Nat) scheduler 1 0 3000000 [] []
    | throw <| IO.userError "Interpreter guard exhausted or invalid execution"
  let .nil := s.initial.data | throw <| IO.userError "Unexpected nonempty output"
  IO.println s!"{s.initial.count} {s.cost} {s.initial.extra}"

public def main (args : List String) : IO Unit := do
  if args == ["--empty"] then return ← emptyRun
  unless args.isEmpty do throw <| IO.userError "Expected no arguments or --empty"
  let prog := Lean.ShareCommon.shareCommon scheduler
  let ((i,j,k,e),s) := ((do
    let x ← save prog.init
    let y ← save prog.update
    let z ← save prog.report
    let e ← save prog.listing
    return (x,y,z,e)) : StateM Index _).run {}
  IO.println s!"{s.lines.size} {i} {j} {k} {e}"
  for w in s.lines do IO.println w
