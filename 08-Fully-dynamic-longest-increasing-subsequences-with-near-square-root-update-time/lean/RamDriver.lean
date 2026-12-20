module

public import DynamicLIS.RamObserve

/-! The executable test harness starts from prefilled arrays of selectable
size. Its decoding, printing and timeouts are outside the machine cost.
It executes the numeric controller until its first reply. The option
    --tree executes the proved tree representation of the same code. -/
set_option autoImplicit false
open DynamicLIS
open DynamicLIS.Square.RAM

def natural (R : Bank Int) : IO Nat := do
  match R.root with
  | .num n => if n ≥ 0 then return n.toNat else throw (IO.userError "negative header")
  | _ => throw (IO.userError "expected numerical field")

def decodeBlock (R : Bank Int) (n : Nat) : IO (List Int) := do
  let len ← natural R.fst.fst
  if len > n then throw (IO.userError "block overflow")
  let mut ans := []
  let mut words := R.fst.snd
  for _ in [:len] do
    match words.root,words.fst.root with
    | .ptr i,.key k =>
      if i ≥ words.mem.used then throw (IO.userError "dangling letter pointer")
      ans := k :: ans
    | _,_ => throw (IO.userError "letter encoding")
    words := words.snd
  if (← natural words) != 0 then throw (IO.userError "block terminator")
  return ans.reverse

def decodeSlots (R : Bank Int) (n count : Nat) : IO (List (List Int)) := do
  let mut slots := R
  let mut ans := []
  for _ in [:count] do
    match slots.root with
    | .ptr i => if i ≥ slots.mem.used then throw (IO.userError "dangling slot pointer")
    | _ => throw (IO.userError "slot count too small")
    ans := (← decodeBlock slots.fst n) :: ans
    slots := slots.snd
  if (← natural slots) != 0 then throw (IO.userError "slot terminator")
  return ans.reverse

def parseLine (s : String) : IO (List Int) :=
  (s.trimAscii.toString.splitOn " ").filter (· != "") |>.mapM fun x => do
    match x.toInt? with
    | some i => return i
    | none => throw (IO.userError "expected integer")

def submit (fields : List Int) (D : Storage Int) (n : Nat) : IO (Nat × Stage Int) := do
  match fields with
  | 0::cap::slots::xs =>
    if cap < 0 || slots < 0 || xs.length > cap then throw (IO.userError "invalid input")
    return (cap.toNat,start cap.toNat slots.toNat xs)
  | [1,i,x] => return (n,.beginEdit D (.insert i.toNat x))
  | [2,i] => return (n,.beginEdit D (.delete i.toNat))
  | [3,i,x] => return (n,.beginEdit D (.substitute i.toNat x))
  | _ => throw (IO.userError "operation syntax")

def checkReply (n : Nat) (D : Storage Int) (result ticks : Nat) : IO Unit := do
  let b ← natural D.live.snd.fst.fst
  let age ← natural D.live.snd.fst.snd
  if b == 0 || b > n+1 || age ≥ b || result != D.report then
    throw (IO.userError "header or cached answer")
  let serving ← decodeSlots D.live.snd.snd n b
  let copying ← decodeSlots D.shadow n age
  let usage := [D.live.mem.used,D.shadow.mem.used,D.live.mem.cells.size,D.shadow.mem.cells.size]
  IO.println s!"{result} {ticks} {b} {age}|{usage}|{serving}|{copying}"

public def main (args : List String) : IO Unit := do
  let rom := fastLink Square.Dual.program
  let tree := args.contains "--tree"
  if args.contains "--size" then
    IO.eprintln s!"ROM instructions {rom.rom.size}"
  let input ← IO.getStdin
  let mut n := 0
  let mut state : Storage Int := ⟨(Blank.allocate 0).bank,(Blank.allocate 0).bank⟩
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (cap,s) ← submit (← parseLine line) state n
    let observed := if tree then runTimed s 0 100000000
      else (s.lower Square.Dual.program).timed rom 0 100000000
    let some (D,result,ticks) := observed
      | throw (IO.userError "transition test timeout")
    n := cap
    state := D
    checkReply n D result ticks
