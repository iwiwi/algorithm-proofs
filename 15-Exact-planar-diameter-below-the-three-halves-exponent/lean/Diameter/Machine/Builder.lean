module

public meta import Lean
public import Diameter.Machine.Self

/-!
# Proof construction for the machine

These elaboration utilities manipulate proof terms. Every emitted
program, cost bound and execution theorem is a kernel declaration.
No metaprogram is called by the machine or by a theorem statement.
-/

namespace Diameter.Machine
public theorem tagValue {v : Word} {i : Nat} (h : v = Word.number i) : v.nat = i := by
  subst v
  rfl
end Diameter.Machine

public meta section

namespace Diameter.Machine.Builder

open Lean Meta

def grade (r k x v : Expr) := mkAppM ``Shape.atGrade #[r,k,x,v]

def zero := mkNatLit 0

def word := mkConst ``Word

def code := mkConst ``Code

def nil := mkApp (mkConst ``Word.int) (mkApp (mkConst ``Int.ofNat) zero)

def ctor (n : Name) (xs : Array Expr := #[]) : MetaM Expr :=
  mkAppM n xs

def wordPair (x y : Expr) := mkApp2 (mkConst ``Word.pair) x y

def pos (s : Expr) (n : Nat) := mkApp2 (mkConst ``Word.atPos) s (mkNatLit n)

def fee (e : Expr) : MetaM Expr := do
  let t ← whnfD (← inferType e)
  if t.isAppOf ``Meter then return ← ctor ``Meter.work #[e]
  return zero

def hasCounter (value : Expr) : MetaM Bool := do
  let .const n _ := value.getAppFn | return false
  return (← getEnv).contains (n ++ `machineCost)

/-- Pure recursive helpers may be charged by a separate exact counter. -/
def measured (value : Expr) : MetaM Expr := do
  if ← hasCounter value then
    let f := value.getAppFn
    return mkAppN (mkConst (f.constName! ++ `machineCost) f.constLevels!) value.getAppArgs
  fee value

structure Entry where
  x : Expr
  form : Expr
  k : Expr
  index : Nat
  proof : Expr
  field : Option Nat := none

structure BackEdge where
  fn : Name
  argc : Nat
  unit : Expr
  limit : Expr
  step : Expr

structure Context where
  state : Expr
  params : List (Expr × Expr) := []
  depth : Nat := 0
  loop : Option BackEdge := none
  inside : Option Syntax := none
  stack : List Entry := []

def Context.more (c : Context) (y : Expr) : Context :=
  {c with state := wordPair y c.state, depth := c.depth+1,
          stack := c.stack.map (fun a => {a with index := a.index+1})}

def Context.push (c : Context) (y x form k hyp : Expr) : Context :=
  let v := c.more y
  {v with stack := ⟨x,form,k,0,hyp,none⟩::v.stack}

def Context.parameter (c : Context) (α : Expr) : Option Expr :=
  (c.params.find? (fun (x,_) => x == α)).map Prod.snd

def shapeName (n : Name) := n ++ `machineShape
def programName (n : Name) := n ++ `machineCode
def rateName (n : Name) := n ++ `machineRate
def paidName (n : Name) := n ++ `machinePaid

def arrow (A x B body : Expr) : MetaM Expr := do
  let S ← mkLambdaFVars #[x] B
  let F ← withLocalDeclD `z body fun v => do
    mkLambdaFVars #[x,v] (← fee v)
  ctor ``Shape.arrow #[A,S,F]

partial def shape (c : Context) (t : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if fuel == 0 then throwError "representing {t} exhausted unfolding fuel"
  let rec go (x : Expr) := shape c x (fuel-1)
  if let some s := c.parameter t then return s
  if t.isForall then
    let dom := t.bindingDomain!
    let a ← go dom
    return ← withLocalDeclD `a dom fun x => do
      let b := t.bindingBody!.instantiate1 x
      arrow a x (← go b) b
  if let .proj `Planar.QPiece.Piece i p := t then
    return ← go (← mkProjection p (getStructureFields (← getEnv) `Planar.QPiece.Piece)[i]!)
  if let .const n _ := t.getAppFn then
    let xs := t.getAppArgs
    let indexed : List (Name × Name) := [
      (`Planar.QPiece.Piece.V,`vertices),(`Planar.QPiece.Piece.D,`darts),(`Planar.QPiece.Piece.F,`faces)]
    if let some key := indexed.lookup n then
      let S ← mkAppM `Planar.QPiece.Piece.G #[xs[0]!]
      let I ← mkAppM (`Planar.QCircuit.Layout.Sphere ++ key) #[S]
      return ← mkAppM `Diameter.Machine.Shape.numbered #[I]
    if n == ``Nat then return mkConst ``Shape.nat
    if n == ``Int then return mkConst ``Shape.int
    if n == ``Bool then return mkConst ``Shape.bool
    if n == ``Unit || n == ``PUnit then return mkConst ``Shape.unit
    if n == ``Fin then return ← ctor ``Shape.fin xs
    if n == ``Decidable then return ← ctor ``Shape.decision xs
    if n == ``Subtype then return ← ctor ``Shape.sub #[← go xs[0]!,xs[1]!]
    for (a,b) in [(``List,``Shape.list),(``Array,``Shape.array),(``Option,``Shape.option),
        (``Meter,``Shape.meter),(``Inhabited,``Shape.inhabited)] do
      if n == a then return ← ctor b #[← go xs[0]!]
    for (a,b) in [(``Prod,``Shape.prod),(``Sum,``Shape.sum)] do
      if n == a then return ← ctor b #[← go xs[0]!,← go xs[1]!]
    if (← getEnv).contains (shapeName n) then
      let mut zs := xs
      for x in xs do
        if (← inferType x).isSort && !(← isProp x) then
          zs := zs.push (← go x)
      let stable := n ++ `stableShape
      let sh := if (← getEnv).contains stable then stable else shapeName n
      return mkAppN (mkConst sh t.getAppFn.constLevels!) zs
  let t' ← whnfD t
  if t != t' then return ← go t'
  throwError "no shape for {t}"

structure Node where
  type : Expr
  form : Expr
  x : Expr
  k : Expr
  program : Expr
  state : Expr
  cost : Expr
  debt : Expr
  proof : Expr

def node (pf : Expr) : MetaM Node := do
  let t ← instantiateMVars (← inferType pf)
  unless t.isAppOfArity ``Paid 8 do throwError "expected Paid, received {t}"
  let v := t.getAppArgs
  return ⟨v[0]!,v[1]!,v[2]!,v[3]!,v[4]!,v[5]!,v[6]!,v[7]!,← instantiateMVars pf⟩

def rule (n : Name) (args : Array Expr) : MetaM Node := do
  node (← ctor n args)

/-- The triangle witness of the bounded-face package is consumed only in proofs.
The executable lookup uses its separate field of three stored darts. -/
def keepField (record field : Name) : Bool :=
  !(record == `Diameter.Triangulated.Bounded && field == `triangle)

def dataType (e : Expr) : MetaM Bool := do
  if (← isProof e) || (← isType e) then return false
  let t ← inferType e
  if t.isForall && t.getForallBody.isSort then return false
  return true

def Node.as (a : Node) (R y : Expr) : MetaM Node := do
  let pr ← mkAppM ``Paid #[R,y,a.k,
    a.program,a.state,a.cost,a.debt]
  node (mkExpectedPropHint a.proof pr)

def varNode (c : Context) (x : Expr) : MetaM Node := do
  let some a := c.stack.find? (fun e => e.x == x) | throwError "no value for {x}"
  if let some j := a.field then
    return ← rule ``Paid.coordinate #[a.form,a.x,a.k,c.state,mkNatLit a.index,mkNatLit j,a.proof]
  rule ``Paid.slot #[a.form,a.x,a.k,c.state,mkNatLit a.index,a.proof]

open Lean.Elab in
def proveBy (target : Expr) (tactic : Syntax) : MetaM Expr := do
  let h ← mkFreshExprSyntheticOpaqueMVar target
  Term.TermElabM.run' <| Term.withoutErrToSorry do
    let gs ← Tactic.run h.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tactic))
    unless gs.isEmpty do
      throwError "unproved frame conditions\n{MessageData.joinSep (gs.map MessageData.ofGoal) "\n"}"
    Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars h

end Diameter.Machine.Builder
