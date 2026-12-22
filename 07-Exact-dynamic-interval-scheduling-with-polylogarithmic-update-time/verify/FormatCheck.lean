module

public import Interval.CensusTheorem
meta import Interval.CensusTheorem

@[expose] public section

/- External consistency test. The diagnostic loops and the comparison
with the theorem's accounting folds are outside the scheduler. -/

open Interval Interval.Live
open Engine
namespace FormatReplay

abbrev D := Domain.integer

open RAM
open OrderedKeys (Tree Slots)
open Engine.Format (Field)
deriving instance DecidableEq for Direct.Value
deriving instance DecidableEq for RAM.Ptr
deriving instance DecidableEq for RAM.Links
deriving instance DecidableEq for RAM.Header
deriving instance DecidableEq for RAM.Cell
deriving instance DecidableEq for OrderedKeys.Tree
deriving instance DecidableEq for OrderedKeys.Slots

def frozen : Config D .finished → Bool
  | .live (.push (.reset ..) _) _ | .live (.push (.refresh ..) _) _ => true
  | _ => false

def handles (fs : List (Field D)) : List (Heap D) :=
  fs.filterMap fun f => match f with
    | .bank a => some a
    | _ => none

def isView (a b : Heap D) : Bool := a == b.take a.length

/-- Recover bank cursor motion directly from the emitted views. -/
def bankStep (s : Storage.Banks D) (z : Config D .finished) : IO (Storage.Banks D) := do
  let views := handles (Census.encoding z)
  let mut u := s
  if frozen z then
    unless s.cold.isEmpty do throw (IO.userError "multiple switches")
    u := ⟨s.live,[]⟩
  for a in views do
    if isView a u.cold || isView a u.live then continue
    unless !frozen z && isView s.live a && isView u.live a && a.length ≤ s.live.length+5 do
      throw (IO.userError "bad array extension")
    u := ⟨u.cold,a⟩
  return u

/-- Match the serialized references to their backing records. -/
def contents (x : Config D .finished) (s : Storage.Banks D)
    (ts : List (Tree D)) (host : Nat) : IO Nat := do
  let fs := Census.encoding x
  let v := Census.atStep x
  let slots := Census.pool v.roles
  unless fs.filterMap Census.treeAt == v.forest &&
      fs.filterMap Census.slotAt == Census.roots v.roles &&
      ts.length + slots.length ≤ host do throw (IO.userError "view or host mismatch")
  for f in fs do
    match f with
    | .spatial t => unless (Census.spatial t).all ts.contains do
        throw (IO.userError "missing host")
    | .slots t => unless (Census.cells t).all slots.contains do
        throw (IO.userError "missing slot")
    | .bank a => unless isView a s.cold || isView a s.live do
        throw (IO.userError "missing array")
    | .path false p =>
      unless p.isEmpty || fs.any (fun q => match q with
        | .path true r => r.drop (r.length-p.length) == p
        | _ => false) do throw (IO.userError "missing owner")
    | _ => pure ()
  let temp := Census.heads x + Engine.Format.buffers fs
  unless temp == Engine.Format.used x && temp == scratch x do
    throw (IO.userError "encoded scratch mismatch")
  return temp

def hostStep (ts : List (Tree D)) (x y : Config D .finished) : IO (List (Tree D)) := do
  let u := Census.atStep x
  let v := Census.atStep y
  let prev := Census.rows u.forest
  let fresh := ((Census.rows v.forest).filter fun t => !prev.contains t).eraseDups
  for t in fresh do
    let .node _ _ l r := t | throw (IO.userError "empty allocation")
    unless (Census.rows [l,r]).all prev.contains do
      throw (IO.userError "missing child")
  let old := Census.pool u.roles
  let mut rest := old
  let mut newRows := 0
  for row in Census.pool v.roles do
    if rest.contains row then rest := rest.erase row else newRows := newRows + 1
  unless fresh.length+newRows ≤ 1 &&
      fresh.length+(Census.pool v.roles).length ≤ old.length+Host.fresh x do
    throw (IO.userError "host rewrite")
  return fresh++ts

/-- Count the encoded cells directly at each step, with no saved-height
or acquired/released counters supplied by the program. -/
def walk (w : Params) (a : Engine.Action D) (shell : Engine.Format.Shell)
    (r : Online.Reply D) : IO Layout.Tally := do
  let mut x := Storage.entry w a
  let mut steps := 0
  let mut high := 0
  let mut leased := Engine.Format.used x
  let mut freed := 0
  let mut created := 0
  let mut retiredPath := 0
  let mut banks := Storage.prior a
  let mut records := Census.rows (Census.atStep x).forest
  repeat
    if let .halt _ := x then break
    unless steps < 100000 do throw (IO.userError "test walk limit")
    let before ← contents x banks records (a.prior+created)
    let need := 4096*(shell.space+banks.count+5+records.length+
        (Census.pool (Census.atStep x).roles).length+Host.fresh x+
        before+Scratch.reserve x+a.input+16)
    unless need ≤ r.peak do throw (IO.userError "transient overflow")
    let extra := Scratch.reserve x
    created := created + Host.fresh x
    retiredPath := retiredPath + Host.release x
    let y := next (program D) x
    let after := Engine.Format.used y
    unless after ≤ before+extra && before+extra ≤ max before after + 4 do
      throw (IO.userError "scratch transfer")
    high := max high before
    leased := leased+extra
    freed := freed+(before+extra-after)
    steps := steps+1
    banks ← bankStep banks y
    records ← hostStep records x y
    x := y
  let .halt v := x | throw (IO.userError "missing return")
  let temp ← contents x banks records (a.prior+created)
  unless temp == 0 && banks.cold.length == v.dropped && banks.live == v.state.mem do
    throw (IO.userError "terminal arrays or scratch")
  let write := v.state.mem.length+v.dropped-a.old
  let acquired := shell.pushed+created+leased+write
  let released := shell.popped+retiredPath+freed+retired v+v.dropped
  let allSteps := steps+2+shell.steps
  let peak := 4096*(shell.space+32+a.input+v.state.mem.length+v.dropped+high+a.prior+created)
  unless a.old+a.prior+shell.before+acquired == released+Online.disposal r.server &&
      r.work == allSteps+acquired+released && r.peak == peak && leased == freed &&
      r.answer == v.state.cached do
    throw (IO.userError "inconsistent public report")
  return ⟨allSteps,acquired,released⟩

def trial (w : Params) (d : List (Online.Span D)) (es : List (Online.Request D)) : IO Unit := do
  let a := Engine.Action.start (Online.initial d)
  let sh := Engine.Format.labeling d.length
  let r := Online.start w d
  let u := Online.usage w r es
  let x := Engine.Format.totals w a r sh es
  let mut m ← walk w a sh r
  let mut p := r
  let mut reg := (Online.initial d).map Job.key
  for e in es do
    let b := Engine.Format.stepAction p e
    let s := Engine.Format.update p.server.pool e
    p := Online.edit w p.server e
    match e,p.handle with
    | .insert _,some k =>
      unless reg.length < w.n && k < w.n && !reg.contains k do
        throw (IO.userError "illegal insertion or bad handle")
      reg := k::reg
    | .erase k,none =>
      unless reg.contains k do throw (IO.userError "illegal deletion")
      reg := reg.erase k
    | _,_ => throw (IO.userError "response kind")
    m := m.add (← walk w b s p)
  unless m.steps == x.steps && m.acquired == x.acquired && m.released == x.released &&
      m.acquired == m.released + u.disposal && m.steps+2*m.acquired == u.work+u.disposal &&
      u.work+u.disposal ≤ Online.budget w.n d.length es.length && u.peak ≤ Layout.words w.n do
    throw (IO.userError "inconsistent history")
  IO.println s!"n={w.n} m={d.length} edits={es.length} steps={m.steps} acquired={m.acquired} released={m.released} final={u.disposal} peak={u.peak}"

def run : IO Unit := do
  let a : Online.Span D := ⟨(-2 : Int),(0 : Int),by change (-2 : Int) < 0; decide⟩
  let b : Online.Span D := ⟨(0 : Int),(2 : Int),by change (0 : Int) < 2; decide⟩
  let c : Online.Span D := ⟨(1 : Int),(3 : Int),by change (1 : Int) < 3; decide⟩
  let y : Online.Span D := ⟨(-3 : Int),(4 : Int),by change (-3 : Int) < 4; decide⟩
  trial (Eval.byCapacity 1 (by decide)) [] []
  trial (Eval.byCapacity 1 (by decide)) []
    [.insert a,.erase 0,.insert b,.erase 0]
  trial (Eval.byCapacity 4 (by decide)) [y,a,b,a]
    [.erase 0,.erase 1,.insert c,.insert b,.erase 2,.erase 1,.erase 3,.erase 0,.insert y]
  trial (Eval.byCapacity 9 (by decide)) [y,a,b,c]
    [.erase 1,.insert b,.insert a,.insert y,.erase 0,.insert c,.erase 2,.insert y,
     .insert a,.erase 4,.erase 3,.insert b,.insert a,.erase 6,.erase 1,.insert a]

end FormatReplay

def main : IO Unit := FormatReplay.run
