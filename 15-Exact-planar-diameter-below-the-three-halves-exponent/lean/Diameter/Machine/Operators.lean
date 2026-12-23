module

public import Diameter.Machine.Data
public meta import Diameter.Machine.Builder

public meta section

/-!
# Selecting primitive execution lemmas

The dispatcher recognizes library constants. The elaborator and the
kernel still check each application of the corresponding rule.
-/

namespace Diameter.Machine.Builder

open Lean Meta

abbrev Translate := Context → Expr → MetaM Node

def simple (n : Name) : Option (Name × Nat) :=
  [(``Prod.fst,``Paid.first,1),(``Prod.snd,``Paid.second,1),(``Prod.mk,``Paid.pair,2),
   (``Bool.and,``Paid.bAnd,2),(``Bool.or,``Paid.bOr,2),(``Bool.not,``Paid.bNot,1),
   (``Nat.log2,``Paid.logarithm,1),(``Nat.cast,``Paid.cast,1),(``Int.ofNat,``Paid.cast,1),
   (``Int.toNat,``Paid.toNat,1),(``Neg.neg,``Paid.ineg,1),(``Nat.succ,``Paid.succ,1),
   (``Nat.decLe,``Paid.nle,2),(``Nat.decLt,``Paid.nlt,2),(``instDecidableEqNat,``Paid.neq,2),
   (``Int.decLe,``Paid.ile,2),(``Int.decLt,``Paid.ilt,2),(``Int.instDecidableEq,``Paid.ieq,2),
   (``instDecidableEqFin,``Paid.finEq,2),(``instDecidableEqBool,``Paid.beq,2),
   (``instDecidableNot,``Paid.dNot,1),(``instDecidableAnd,``Paid.dAnd,2),
   (``instDecidableOr,``Paid.dOr,2),(``Decidable.decide,``Paid.testBit,1),
   (``List.length,``Paid.length,1),(``List.reverse,``Paid.reverse,1),
   (``List.tail,``Paid.tail,1),(``List.take,``Paid.take,2),(``List.drop,``Paid.drop,2),
   (``List.range,``Paid.range,1),(``List.cons,``Paid.cons,2),
   (``Array.toList,``Paid.toList,1),(``List.toArray,``Paid.toArray,1),
   (``Meter.out,``Paid.work,1),(``Fin.val,``Paid.finVal,1),
   (``Inhabited.default,``Paid.defaultVal,1),(``Subtype.val,``Paid.subVal,1),
   (``Option.some,``Paid.something,1)].lookup n

def arithmetic (n : Name) : Option (Name × Name) :=
  [(``HAdd.hAdd,``Paid.nadd,``Paid.iadd),(``HSub.hSub,``Paid.nsub,``Paid.isub),
   (``HMul.hMul,``Paid.nmul,``Paid.imul),(``HDiv.hDiv,``Paid.ndiv,``Paid.idiv),
   (``HMod.hMod,``Paid.nrem,``Paid.irem),(``Max.max,``Paid.nmax,``Paid.imax),
   (``Min.min,``Paid.nmin,``Paid.imin)].lookup n

def Node.view (a : Node) (c : Context) (x : Expr) : MetaM Node := do
  let R ← shape c (← inferType x)
  a.as R x

def primitive (run : Translate) (c : Context) (x : Expr) : MetaM (Option Node) := do
  if let some _ := x.rawNatLit? then
    return some (← rule ``Paid.number #[c.state,x])
  let .const n _ := x.getAppFn | return none
  let xs := x.getAppArgs
  let last := fun k => xs[xs.size-1-k]!
  let one := fun k => run c (last k)
  let lib := fun key args => do return some (← rule key args)
  if n == ``Nat.zero then return ← lib ``Paid.number #[c.state,x]
  if n == ``Array.mk then return some (← (← rule ``Paid.toArray #[(← one 0).proof]).view c x)
  if n == ``OfNat.ofNat then
    if xs[0]!.isConstOf ``Nat then return ← lib ``Paid.number #[c.state,x]
    if xs[0]!.isConstOf ``Int then return ← lib ``Paid.integer #[c.state,x]
    if xs[0]!.isAppOf ``Fin then
      let i ← mkAppM ``Fin.val #[x]
      unless i.hasFVar do
        return some (← (← rule ``Paid.number #[c.state,i]).view c x)
  if n == ``Bool.true || n == ``Bool.false then return ← lib ``Paid.bit #[c.state,x]
  if n == ``Unit.unit || n == ``PUnit.unit then return ← lib ``Paid.unit #[x,c.state]
  if n == ``Option.none then return ← lib ``Paid.nothing #[c.state,← shape c xs[0]!]
  if n == ``List.nil then return ← lib ``Paid.nil #[c.state,← shape c xs[0]!]
  if n == ``Sum.inl then return ← lib ``Paid.inl #[← shape c xs[1]!, (← one 0).proof]
  if n == ``Sum.inr then return ← lib ``Paid.inr #[← shape c xs[0]!, (← one 0).proof]
  if n == ``Meter.mk || n == ``Decidable.intro || n == ``Meter.add || n == ``Subtype.mk || n == ``Fin.mk then
    return some (← (← one 1).view c x)
  if n == ``Meter.unit || n == ``Inhabited.mk then return some (← (← one 0).view c x)
  if n == ``GetElem?.getElem? || n == ``GetElem.getElem then
    let maybe := n == ``GetElem?.getElem?
    let a ← one (if maybe then 1 else 2)
    let b ← one (if maybe then 0 else 1)
    let b ← if b.type.isAppOf ``Fin then rule ``Paid.finVal #[b.proof] else pure b
    let arr := a.type.isAppOf ``Array
    if maybe then
      return ← lib (if arr then ``Paid.readArray else ``Paid.getOpt) #[a.proof,b.proof]
    return ← lib (if arr then ``Paid.getArray else ``Paid.get) #[a.proof,b.proof,last 0]
  if n == ``Array.size then
    let a ← rule ``Paid.toList #[(← one 0).proof]
    return some (← (← rule ``Paid.length #[a.proof]).view c x)
  if n == ``HAppend.hAppend then
    unless (← whnfD xs[0]!).isAppOf ``List do return none
    return ← lib ``Paid.join #[(← one 1).proof,(← one 0).proof]
  if let some (key,count) := simple n then
    if xs.size < count then return none
    let args ← (xs.extract (xs.size-count) xs.size).mapM fun y => do return (← run c y).proof
    return ← lib key args
  if n == ``HPow.hPow then
    if !(last 0).hasFVar then
      return ← lib ``Paid.fixedPower #[last 0,(← one 1).proof]
    unless ← isDefEq (last 1) (mkNatLit 2) do throwError "variable exponent with base {last 1}"
    return ← lib ``Paid.oneBit #[(← one 0).proof]
  if let some (a,b) := arithmetic n then
    let z ← one 1
    let key := if z.type.isConstOf ``Int then b else a
    return ← lib key #[z.proof,(← one 0).proof]
  return none

end Diameter.Machine.Builder
