module
public import Reach.ReplayStream

@[expose] public section

/-!
One line per independent instance. An input begins with n, m and the m ordered
endpoint pairs. Each subsequent triple is a tag (1 insert, 2 delete, 3 ask)
and its endpoints. Each output position is '-' for an edit or a query bit.
Decoding, I/O and the optional diagnostics are outside the proof of native_stream.
-/
open Reach Alg Process

def readPairs : List Nat → Option Wave.Arcs
  | [] => some []
  | a::b::l => ((a,b) :: ·) <$> readPairs l
  | _ => none

def readCommands : List Nat → Option (List Cmd)
  | [] => some []
  | k::a::b::l => ((k,a,b) :: ·) <$> readCommands l
  | _ => none

def parse (s : String) : Option (Nat × Wave.Arcs × List Cmd) := do
  let n::m::L ← (s.splitOn " ").mapM String.toNat? | none
  guard (2*m ≤ L.length)
  let A ← readPairs (L.take (2*m))
  let U ← readCommands (L.drop (2*m))
  guard (A.all (fun z => z.1 < n && z.2 < n))
  guard (U.all (fun z => z.1 > 0 && z.1 ≤ 3 && z.2.1 < n && z.2.2 < n))
  return (n,A,U)

def outChar : Option Bool → Char
  | none => '-'
  | some true => '1'
  | some false => '0'

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    let some (n,A,U) := parse s.trimAscii.toString | throw (IO.userError "Malformed online input")
    let t ← IO.monoMsNow
    let x := Replay.init n A
    if args.contains "--inspect" then
      IO.eprintln s!"{n} vertices, {A.length} initial arcs, height {x.c.h}, {(← IO.monoMsNow) - t} ms init"
    let bits := Replay.runCommands x U
    output.putStrLn (String.ofList (bits.map outChar))
    output.flush
    if args.contains "--inspect" then
      IO.eprintln s!"{U.length} commands, {(← IO.monoMsNow) - t} ms total"
