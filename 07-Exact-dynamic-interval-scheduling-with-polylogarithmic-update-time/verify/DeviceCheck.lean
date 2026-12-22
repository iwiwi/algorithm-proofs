module

public import Interval.RegisterTheorem
meta import Interval.RegisterTheorem

@[expose] public section

/- External diagnostics. The executing driver, the profile and the
standalone physical worker are compared on the whole state. Profiling
and diagnostic replays in this file are outside the scheduler. -/
open Interval Interval.Live
open RAM Phys Engine

deriving instance DecidableEq for Direct.Value
deriving instance DecidableEq for RAM.Ptr
deriving instance DecidableEq for RAM.Links
deriving instance DecidableEq for RAM.Header
deriving instance DecidableEq for RAM.Cell
deriving instance DecidableEq for OrderedKeys.Tree
deriving instance DecidableEq for OrderedKeys.Slots
deriving instance DecidableEq for Phys.Control
deriving instance DecidableEq for Phys.State
deriving instance DecidableEq for Engine.Done

abbrev D := Domain.integer
abbrev Snapshot := Phys.State D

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

def handleLine (p : Option (Params × Snapshot)) (line : List String) :
    IO (Params × Engine.Action D) := do
  match p,line with
  | _,"init"::n::d::xs =>
    let cap ← natArg n
    let depth ← natArg d
    if h : 0 < cap ∧ cap ≤ 2^depth then
      let w : Params := ⟨cap,depth,h.1,h.2⟩
      return (w,.start (← jobsArg xs))
    throw (IO.userError "invalid parameters")
  | some (w,s),op::args =>
    let e : Edit Int ← match args with
      | [a,b,c] => do pure (.put (← jobArg a b c))
      | [a] => do pure (.del (← natArg a))
      | _ => throw (IO.userError "invalid edit")
    -- The extra mode tests evacuation even when the true threshold
    -- is unreachable on the small examples.
    let s' := if op == "force" then {s with delta := Live.capacity w - 1} else s
    return (w,.edit s' e)
  | _,_ => throw (IO.userError "expected initial state")

def beforeCursor (i : Nat) : RAM.Ptr D → Bool
  | .addr k => decide (k < i)
  | _ => true

def replay (w : Params) (a : Engine.Action D) : IO (Result Snapshot × String) := do
  let r := Device.run w a
  let (stop,m) := Device.inspect w a
  let .halt z := stop | throw (IO.userError "profile timeout")
  let .halt v := Device.execute w a | throw (IO.userError "pilot timeout")
  let driver := Engine.run w a
  let y := match a with
    | .start xs => Phys.start w xs
    | .edit s e => Phys.edit w s e
  unless v == z && v.state == r.state && r.state == y.state && driver.state == r.state do
    throw (IO.userError "unequal full states")
  let q := Engine.query r.state
  let .halt num := q.stop | throw (IO.userError "read timeout")
  unless num == r.answer && q.steps == 2 && q.high == 1 && y.answer == num do
    throw (IO.userError "cached result")
  let prior := a.prior
  let drop := v.dropped
  let write := v.state.mem.length + drop - a.old
  let gone := Engine.retired v
  let count := Phys.host v.state.ctl
  unless a.old + write == v.state.mem.length + drop && write ≤ 5*m.steps do
    throw (IO.userError "array accounting")
  unless prior + m.made == count + gone + m.cleared do
    throw (IO.userError "host accounting")
  unless m.saved == 0 && m.acquired == m.released && m.acquired ≤ 1 + 7*m.steps do
    throw (IO.userError "scratch accounting")
  unless r.work ≤ 32*driver.work && r.peak ≤ driver.peak && r.work ≥ driver.work do
    throw (IO.userError "failed cost simulation")
  let charges := s!"{m.steps} {m.high} {write} {drop} {m.made} {m.cleared} {gone} {m.acquired} {m.released}"
  return (r,charges)

def inspect (w : Params) (r : Result Snapshot) (extra : String) : IO Unit := do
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
  let header := s!"{r.answer} {r.work} {r.peak} {s.age} {s.seed} {s.delta} {len} {Phys.host s.ctl} {tr.size} {extra}"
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
      let (w,a) ← handleLine state args
      let (r,extra) ← replay w a
      inspect w r extra
      state := some (w,r.state)
