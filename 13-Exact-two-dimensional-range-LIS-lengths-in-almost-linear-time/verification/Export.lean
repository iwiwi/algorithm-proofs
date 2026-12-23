module

import RangeLIS.RecoveryCost
meta import RangeLIS.RecoveryCost
import RangeLIS.Peak
meta import RangeLIS.Peak

/-!
Export the programs used by the proofs for independent execution.
The source format uses prefix notation. The word format gives each
instruction a row with an opcode and three numeric fields. All child
indices refer to earlier rows. Sharing a syntax node never shares
its evaluation.
-/

open RangeLIS RangeLIS.CPU

def opName : Op → String
  | .id => "id"
  | .lit n => s!"lit{n}"
  | .left => "left"
  | .right => "right"
  | .isPair => "pair?"
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .lt => "lt"
  | .max => "max"
  | .eq => "eq"

def emit : Code → List String → List String
  | .op o, t => opName o :: t
  | .seq p q, t => "seq" :: emit p (emit q t)
  | .fork p q, t => "fork" :: emit p (emit q t)
  | .test p q r, t => "test" :: emit p (emit q (emit r t))
  | .fn p, t => "fn" :: emit p t
  | .again, t => "again" :: t

def regNumber : Reg → Nat
  | .r0 => 0
  | .r1 => 1
  | .r2 => 2
  | .r3 => 3
  | .r4 => 4

def unaryOp : Unary → Nat
  | .left .a => 10
  | .left .b => 11
  | .right .a => 12
  | .right .b => 13
  | .put r => 14 + regNumber r
  | .emit => 19
  | .base => 31
  | .rounds => 32
  | .pin => 33

def binaryOp : Binary → Nat
  | .alloc .a => 20
  | .alloc .b => 21
  | .add => 22
  | .sub => 23
  | .mul => 24
  | .div => 25
  | .mod => 26
  | .max => 27
  | .min => 28
  | .lt => 29
  | .eq => 30
  | .configure => 34
  | .fetch => 35
  | .write => 36

abbrev Row := Nat × Nat × Nat × Nat

structure Book where
  index : Std.HashMap Row Nat
  rows : Array Row

def save (key : Row) (s : Book) : Nat × Book :=
  match s.index[key]? with
  | some i => (i,s)
  | none =>
    let i := s.rows.size
    (i,⟨s.index.insert key i,s.rows.push key⟩)

def visit : Expr → Book → Nat × Book
  | .val i, s => save (0,i,0,0) s
  | .slot i, s => save (1,i,0,0) s
  | .width, s => save (2,0,0,0) s
  | .take, s => save (3,0,0,0) s
  | .get r, s => save (4,regNumber r,0,0) s
  | .again, s => save (5,0,0,0) s
  | .bind p q, s =>
    let (x,s) := visit p s
    let (y,s) := visit q s
    save (6,x,y,0) s
  | .test p q r, s =>
    let (x,s) := visit p s
    let (y,s) := visit q s
    let (z,s) := visit r s
    save (7,x,y,z) s
  | .scope p q, s =>
    let (x,s) := visit p s
    let (y,s) := visit q s
    save (8,x,y,0) s
  | .one o p, s =>
    let (x,s) := visit p s
    save (unaryOp o,x,0,0) s
  | .two o p q, s =>
    let (x,s) := visit p s
    let (y,s) := visit q s
    save (binaryOp o,x,y,0) s

def programs (mode : Setting) :=
  let p := preWith mode
  let q := askWith mode
  let left := prepare mode p q
  let right := ask p q
  let M := left.mass + right.mass
  let k := CPU.offset (RAM.listing (.fork p q)) M (multiplier p.nodes + multiplier q.nodes)
  (left,right,k,M)

def swiftPrograms (sched : Schedule) :=
  let p := Fast.swiftSetup sched
  let q := Fast.swiftAsk sched
  let left := prepare (.wide sched) p q
  let right := ask p q
  let M := left.mass + right.mass
  let B := Fast.coefficient p.nodes + Fast.coefficient q.nodes
  let k := CPU.swiftOffset (RAM.listing (.fork p q)) M B
  (left,right,k,M)

def capped := Schedule.limited (logN (4*(Blocks.growthScale*4)))

def packetPrograms (s : Schedule) :=
  let p := Blocks.blockSetup s
  let q := Blocks.blockAsk s
  let left := prepare (.wide s) p q
  let right := ask p q
  let M := left.mass + right.mass
  let B := Blocks.runConstant p.nodes + Blocks.runConstant q.nodes
  let k := CPU.packetOffset (RAM.listing (.fork p q)) M B
  (left,right,k,M)

def reportPrograms (s : Schedule) :=
  let p := Report.indexSetup s
  let q := Report.recoverChain s
  let left := prepare (.wide s) p q
  let right := sendAsk p q
  let M := left.mass + right.mass
  let B := Blocks.runConstant (2*p.nodes) + Blocks.runConstant (4*q.nodes)
  let k := CPU.packetOffset (RAM.listing (.fork p q)) M B
  (left,right,k,M)

def printWords (pre ask : Expr) (k slope mass : Nat) (cold : Bool) : IO Unit := do
  let (x,s) := visit pre ⟨{},#[]⟩
  let (y,s) := if cold then (x,s) else visit ask s
  IO.println s!"{k} {slope} {mass} {x} {y} {s.rows.size}"
  for (op,a,b,c) in s.rows do
    IO.println s!"{op} {a} {b} {c}"

def ordinary : String → Option Setting
  | "static" => some .batch
  | "middle" => some .middle
  | "quick" => some .quick
  | "wide" => some (.wide .regular)
  | "star" => some (.wide .star)
  | _ => none

def usage := IO.userError "expected (source|word) (batch|slabs|static|middle|quick|wide|star|accelerated|accelerated-star|packet|packet-regular|capped|report|report-regular|report-capped)"

public def main (args : List String) : IO Unit := do
  match args with
  | ["source", scheme] =>
    let p ← match scheme with
      | "batch" => pure allProgram
      | "slabs" => pure Slab.worker
      | "report" => pure (.fork (Report.indexSetup .star) (Report.recoverChain .star))
      | "report-regular" => pure (.fork (Report.indexSetup .regular) (Report.recoverChain .regular))
      | "report-capped" => pure (.fork (Report.indexSetup capped) (Report.recoverChain capped))
      | "packet" => pure (.fork (Blocks.blockSetup .star) (Blocks.blockAsk .star))
      | "packet-regular" => pure (.fork (Blocks.blockSetup .regular) (Blocks.blockAsk .regular))
      | "capped" => pure (.fork (Blocks.blockSetup capped) (Blocks.blockAsk capped))
      | "accelerated" => pure (.fork (Fast.swiftSetup .regular) (Fast.swiftAsk .regular))
      | "accelerated-star" => pure (.fork (Fast.swiftSetup .star) (Fast.swiftAsk .star))
      | _ => match ordinary scheme with
        | some mode => pure (.fork (preWith mode) (askWith mode))
        | none => throw usage
    IO.println (String.intercalate " " (emit p []))
  | ["word", "batch"] =>
    let p := batch allProgram
    let k := CPU.offset (RAM.listing allProgram) p.mass (multiplier allProgram.nodes)
    printWords p p k 2 p.mass true
  | ["word", "slabs"] =>
    let p := Slab.binary
    printWords p p Slab.wordBase 2 p.mass true
  | ["word", scheme] =>
    let (p,q,k,m) ← match scheme with
      | "report" => pure (reportPrograms .star)
      | "report-regular" => pure (reportPrograms .regular)
      | "report-capped" => pure (reportPrograms capped)
      | "packet" => pure (packetPrograms .star)
      | "packet-regular" => pure (packetPrograms .regular)
      | "capped" => pure (packetPrograms capped)
      | "accelerated" => pure (swiftPrograms .regular)
      | "accelerated-star" => pure (swiftPrograms .star)
      | _ => match ordinary scheme with
        | some mode => pure (programs mode)
        | none => throw usage
    printWords p q k (if ["packet", "packet-regular", "capped", "report", "report-regular", "report-capped"].contains scheme then 104 else 2) m false
  | _ => throw usage
