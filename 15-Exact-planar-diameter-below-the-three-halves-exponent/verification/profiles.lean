module

public import Diameter.CompressBlock
public import Diameter.Classes
public import Diameter.HeavyReady

@[expose] public section

/-!
Direct tests of one-sided comparison, support, prefix sums, normalized
naming, heavy row exceptions and the two variation counters.
-/

namespace ProfilesTest

open Diameter Planar.QCircuit

abbrev Input := StateT (List String) IO

def integer : Input Int := do
  let s::xs ← get | throw (IO.userError "truncated case")
  set xs
  let some i := s.toInt? | throw (IO.userError "expected integer")
  return i

def index (n : Nat) : Input (Fin n) := do
  let i ← integer
  if e : 0 ≤ i ∧ i.toNat < n then return ⟨i.toNat,e.2⟩
  throw (IO.userError "invalid index")


def natural : Input Nat := do
  let i ← integer
  if i < 0 then throw (IO.userError "expected a natural number")
  return i.toNat

def collect (n : Nat) (f : Input α) : Input (List α) := (List.range n).mapM fun _ => f

def ints (n : Nat) : Input (Array Int) := do return (← collect n integer).toArray

def parse : Input (List Int) := do
  let m ← natural
  let n ← natural
  let D ← natural
  let b ← natural
  let J ← natural
  let c ← natural
  let F ← natural
  let short ← collect (← natural) natural
  let near ← collect (← natural) natural
  let data := (← collect m (ints n)).toArray
  let source ← collect m do
    let r ← collect (← natural) (index m)
    let a ← ints m
    return (r,a)
  if pos : 0 < m then
    let f (i : Fin m) (j : Nat) := data[i.val]![j]!
    let I := Index.fin m
    let labels : Tiny.Labels (Fin m) :=
      ⟨m,fun i => i.val,fun i => if h : i < m then ⟨i,h⟩ else ⟨0,pos⟩⟩
    let piece (x : Fin m) : Tiny.Data (Fin m) :=
      let (p,d) := source[x.val]!
      ⟨[x,x],p,fun _ j => Meter.unit d[j.val]!⟩
    let xs := I.list.map piece
    let a := (Tiny.library labels f n).out
    let views := (Short.allViews I a n xs).out
    let z := Tiny.compressBlock I labels xs n 0 0 f
    let upper := Tiny.blockPrice m (depth m) m n 2
      (xs.map (fun s => s.ports.length) |>.foldl max 1) n 0 m
    let keep := (Cuts.classify I z.out n D).out
    let codes := (Window.codes z.out b J c F short near).out
    let showRow (x : Fin m) :=
      let code := z.out.code x
      let y := if h : x.val+1 < m then views ⟨x.val+1,h⟩ else views ⟨0,pos⟩
      let r := views x
      let table := (Short.mark a.rows n r).out
      let window := Window.seat z.out b J c F codes x
      [if keep x then (1:Int) else 0,window.val,code.tag,code.initial,r.parts.length] ++
        (List.range n).flatMap fun i =>
          [z.out.value code.tag i, (Short.sumTo a.rows y (i+1)).out,
            (Short.support table y i).out, if (Short.same a.rows table y i).out then 1 else 0]
    return [Int.ofNat z.out.count,Int.ofNat z.work,Int.ofNat upper] ++ I.list.flatMap showRow
  throw (IO.userError "expected a row")

end ProfilesTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) ← ProfilesTest.parse.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println (String.intercalate " " (out.map toString))
