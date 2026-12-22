module

public import Interval.OnlineTheorem
meta import Interval.OnlineTheorem

@[expose] public section

/- Public interface driver. Diagnostic scans and output are outside
the request cost. The driver keeps only the public server between requests. -/
open Interval Interval.Live
open RAM Phys Engine

abbrev D := Domain.integer

def natArg (s : String) : IO Nat := do
  if let some n := s.toNat? then return n
  throw (IO.userError "invalid natural")

def intArg (s : String) : IO Int := do
  if let some n := s.toInt? then return n
  throw (IO.userError "invalid integer")

def spanArg (b c : String) : IO (Online.Span D) := do
  let l ← intArg b
  let r ← intArg c
  if h : l < r then return ⟨l,r,h⟩
  throw (IO.userError "invalid endpoints")

def batch : List String → IO (List (Online.Span D))
  | [] => pure []
  | l::r::xs => do return (← spanArg l r)::(← batch xs)
  | _ => throw (IO.userError "missing endpoint")

def request (prev : Option (Params × Online.Server D)) (line : List String) :
    IO (Params × Online.Reply D) := do
  match prev,line with
  | _,"init"::n::xs =>
    let cap ← natArg n
    if h : 0 < cap then
      let w := Eval.byCapacity cap h
      return (w, Online.start w (← batch xs))
    throw (IO.userError "zero capacity")
  | some (w,s),["+",l,r] => return (w, Online.edit w s (.insert (← spanArg l r)))
  | some (w,s),["-",k] => return (w, Online.edit w s (.erase (← natArg k)))
  | _,_ => throw (IO.userError "invalid public command")

def report (w : Params) (r : Online.Reply D) : IO Unit := do
  let q := Online.read r.server
  let .halt a := q.stop | throw (IO.userError "read timeout")
  unless a == r.answer && q.steps == 2 && q.high == 1 do
    throw (IO.userError "read mismatch")
  let s := r.server.core
  let p := r.server.pool
  let k := r.handle.getD w.n
  let head := s!"{k} {a} {r.work} {r.peak} {Online.disposal r.server} {s.age} {p.top} {p.free.length}"
  let mut fields := [head] ++ p.free.map toString
  for i in [:p.top] do
    if let some j := (Eval.lookup s.ctl.slots (Live.effective w).w i).value then
      unless i == j.key do throw (IO.userError "handle mismatch")
      fields := fields ++ [s!"{i},{Int.repr j.l},{Int.repr j.r}"]
  IO.println (String.intercalate " " fields)

def main : IO Unit := do
  let src ← IO.getStdin
  let mut state := none
  repeat
    let line ← src.getLine
    if line.isEmpty then break
    let args := (line.trimAscii.toString.splitOn " ").filter (· != "")
    if !args.isEmpty then
      let (w,r) ← request state args
      report w r
      state := some (w,r.server)
