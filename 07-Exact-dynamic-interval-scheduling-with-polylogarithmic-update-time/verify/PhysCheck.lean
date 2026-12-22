module

public import Interval.PhysHistory
meta import Interval.PhysHistory

@[expose] public section

/- Signed-key replay driver for the physical worker. All traversals
in inspect are diagnostics, run after each measured operation. -/
open Interval Interval.Live
open RAM Phys
abbrev D := Domain.integer
abbrev Engine := Phys.State D

def natArg (s : String) : IO Nat := do
  if let some n := s.toNat? then return n
  throw (IO.userError "invalid natural")

def intArg (s : String) : IO Int := do
  if let some n := s.toInt? then return n
  throw (IO.userError "invalid integer")

def jobArg (a b c : String) : IO (Job Int) := do
  let l ← intArg b
  let r ← intArg c
  if h : l < r then return ⟨← natArg a,l,r,h⟩
  throw (IO.userError "invalid endpoints")

def jobsArg : List String → IO (Pool Int)
  | [] => pure []
  | a::b::c::xs => do return (← jobArg a b c)::(← jobsArg xs)
  | _ => throw (IO.userError "invalid jobs")

def handleLine (p : Option (Params × Engine)) (line : List String) :
    IO (Params × Result Engine) := do
  match p,line with
  | _,"init"::n::d::xs =>
    let cap ← natArg n
    let depth ← natArg d
    if h : 0 < cap ∧ cap ≤ 2^depth then
      let w : Params := ⟨cap,depth,h.1,h.2⟩
      return (w,Phys.start w (← jobsArg xs))
    throw (IO.userError "invalid parameters")
  | some (w,s),op::args =>
    let e : Edit Int ← match args with
      | [a,b,c] => do pure (.put (← jobArg a b c))
      | [a] => do pure (.del (← natArg a))
      | _ => throw (IO.userError "invalid edit")
    -- The extra mode tests evacuation even when the true threshold
    -- is unreachable on the small examples.
    let s' := if op == "force" then {s with delta := Live.capacity w - 1} else s
    return (w,Phys.edit w s' e)
  | _,_ => throw (IO.userError "expected initial state")

def beforeCursor (i : Nat) : RAM.Ptr D → Bool
  | .addr k => decide (k < i)
  | _ => true

def inspect (w : Params) (r : Result Engine) : IO Unit := do
  let s := r.state
  let h := s.mem
  let stack := s.ctl.stack
  let len := h.length
  unless beforeCursor len stack do throw (IO.userError "root")
  let mut i := 0
  for c in h do
    let t := c.refs
    unless [t.a,t.b,t.c,t.d,t.e,t.f].all (beforeCursor i) do
      throw (IO.userError "forward edge")
    i := i+1
  let report := (Phys.readCount h stack).value
  let read := Phys.query s
  if report != r.answer || read.value != r.answer || read.code.time != 1 then
    throw (IO.userError "read mismatch")
  let active := (Phys.collect h (len+1) stack).value
  let slots := s.ctl.slots
  let depth := (Live.effective w).w
  let mut jobs := #[]
  for k in [:w.n] do
    let found := (Eval.lookup slots depth k).value
    if let some j := found then
      unless j.key == k do throw (IO.userError "invalid handle")
      jobs := jobs.push j
  let sorted := active.mergeSort (fun x y => x.key ≤ y.key)
  unless sorted == jobs.toList do throw (IO.userError "owner mismatch")
  let tr := s.ctl.tree
  unless tr.size == Eval.vertices tr do throw (IO.userError "vertex count")
  let header := s!"{r.answer} {r.work} {r.peak} {s.age} {s.seed} {s.delta} {len} {Phys.host s.ctl} {tr.size}"
  let contents := jobs.toList.map (fun j => s!"{j.key},{(j.l : Int)},{(j.r : Int)}")
  IO.println (String.intercalate " " (header::contents))

def main : IO Unit := do
  let src ← IO.getStdin
  let mut state := none
  repeat
    let line ← src.getLine
    if line.isEmpty then break
    let args := (line.trimAscii.toString.splitOn " ").filter (· != "")
    if !args.isEmpty then
      let (w,r) ← handleLine state args
      inspect w r
      state := some (w,r.state)
