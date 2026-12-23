module

public meta import Diameter.Machine.Inspect

public meta section

namespace Diameter.Machine.Builder

open Lean Meta

def weaken (n : Node) (w : Expr) (h : Expr) : MetaM Node := do
  let p ← ctor ``Paid.strengthen #[n.proof,h]
  let v ← node p
  unless ← isDefEq v.cost w do throwError "invalid work change"
  return v

def projectZero (A k x : Expr) : MetaM Expr :=
  withLocalDeclD `z word fun z => do
    let a ← grade A k x z
    let b ← grade A zero x z
    unless ← isDefEq a b do throwError "argument {x} has a variable execution cost"
    withLocalDeclD `h a fun h => mkLambdaFVars #[z,h] h

def use (a b : Node) : MetaM Node := do
  let unpriced ← projectZero b.form b.k b.x
  rule ``Paid.use #[a.proof,b.proof,unpriced]

def binding (run : Translate) (c : Context) (e : Expr) : MetaM Node := do
  let .letE n t v b _ := e | throwError "expected a let expression"
  if !(← dataType v) || (t.isConstOf ``Nat && (v.find? (·.isConstOf ``Meter.work)).isSome) then
    return ← run c (b.instantiate1 v)
  let a ← run c v
  withLetDecl n t v fun x =>
    withLocalDeclD `y word fun y => do
      let h ← grade a.form a.k x y
      withLocalDeclD `h h fun m => do
        let ctx := c.push y x a.form a.k m
        let t ← run ctx (b.instantiate1 x)
        let r ← mkLambdaFVars #[x,y,m] t.proof
        let g ← mkLambdaFVars #[x] t.form
        rule ``Paid.bind #[a.proof,g,e,r]

/-- Do not evaluate a whole solver to test for a zero-price expression.
The comparisons involving work counters are done by the charge rules. -/
def freeOfWork (q : Expr) : MetaM Bool := do
  if (q.find? (·.isAppOf ``Meter.work)).isSome then return false
  isDefEq q zero

partial def underZero (a : Expr) : MetaM Expr := do
  if a.isAppOfArity ``Max.max 4 then
    let xs := a.getAppArgs
    return ← ctor ``Nat.max_le_of_le_of_le #[← underZero xs[2]!,← underZero xs[3]!]
  if a.isAppOfArity ``dite 5 then
    let xs := a.getAppArgs
    let side (f P : Expr) := withLocalDeclD `h P fun h => do
      mkLambdaFVars #[h] (← underZero (mkApp f h).headBeta)
    return ← ctor ``switchLe #[xs[1]!,xs[2]!,xs[3]!,xs[4]!,zero,
      ← side xs[3]! xs[1]!,← side xs[4]! (mkNot xs[1]!)]
  if a.isAppOf ``HAdd.hAdd || a.isAppOf ``Nat.add then
    let xs := a.getAppRevArgs
    return ← ctor ``Nat.add_le_add #[← underZero xs[1]!,← underZero xs[0]!]
  if ← freeOfWork a then return mkApp (mkConst ``Nat.le_refl) zero
  throwError "positive cost {a}"

partial def noDebt (a : Expr) : MetaM Expr := do
  if a.isAppOfArity ``dite 5 then
    let xs := a.getAppArgs
    let side (f P : Expr) := withLocalDeclD `h P fun h => do
      mkLambdaFVars #[h] (← noDebt (mkApp f h).headBeta)
    return ← ctor ``Bill.zeroSwitch #[xs[1]!,xs[2]!,xs[3]!,xs[4]!,
      ← side xs[3]! xs[1]!,← side xs[4]! (mkNot xs[1]!)]
  if a.isAppOf ``HAdd.hAdd then
    let xs := a.getAppRevArgs
    return ← ctor ``Bill.zeroPlus #[← noDebt xs[1]!,← noDebt xs[0]!]
  if ← isDefEq a (mkConst ``emptyBill) then return ← mkEqRefl a
  throwError "recursive call {a}"

def tidy (a : Node) : MetaM Node := do
  let try0 (x : Expr) : MetaM (Expr × Expr) := do
    try return (zero, ← underZero x)
    catch _ => return (x,mkApp (mkConst ``Nat.le_refl) x)
  let (q,l) ← try0 a.cost
  try
    rule ``Paid.normalize #[a.proof,q,mkConst ``emptyBill,l,← noDebt a.debt]
  catch _ => rule ``Paid.normalize #[a.proof,q,a.debt,l,← mkEqRefl a.debt]

def conditional (run : Translate) (c : Context) (e : Expr) (dep : Bool) : MetaM Node := do
  let x := e.getAppArgs
  let a ← run c x[2]!
  let form ← shape c x[0]!
  let build (P f : Expr) : MetaM (Expr × Expr) :=
    withLocalDeclD `h P fun h => do
      let y := if dep then (mkApp f h).headBeta else f
      let b ← run c y
      return (← mkLambdaFVars #[h] y,← mkLambdaFVars #[h] b.proof)
  let (b,bp) ← build x[1]! x[3]!
  let (z,zp) ← build (mkNot x[1]!) x[4]!
  tidy (← rule ``Paid.branch #[a.proof,form,b,z,bp,zp])

def noCost (x : Expr) := mkApp (mkConst ``Nat.zero_le) x

partial def partOf (a b : Expr) (fuel : Nat := 50) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  if ← withReducible (isDefEq a b) then return some (mkApp (mkConst ``Nat.le_refl) a)
  if b.isAppOf ``HAdd.hAdd || b.isAppOf ``Nat.add then
    let xs := b.getAppRevArgs
    if let some h ← partOf a xs[1]! (fuel-1) then
      return some (← ctor ``Nat.le_trans #[h,← ctor ``Nat.le_add_right #[xs[1]!,xs[0]!]])
    if let some h ← partOf a xs[0]! (fuel-1) then
      return some (← ctor ``Nat.le_trans #[h,← ctor ``Nat.le_add_left #[xs[0]!,xs[1]!]])
    return none
  if ← isDefEq a b then return some (mkApp (mkConst ``Nat.le_refl) a)
  if b.isAppOf ``Meter.work then
    let o ← whnfD b.appArg!
    if o.isAppOf ``Meter.mk then return ← partOf a o.appArg! (fuel-1)
  if b.isLet || b.getAppFn.isLambda || b.isFVar then
    let z ← zetaReduce b
    if z != b then return ← partOf a z (fuel-1)
  return none

partial def bound (a b : Expr) : MetaM Expr := do
  if a.isAppOfArity ``Max.max 4 then
    let xs := a.getAppArgs
    return ← ctor ``Nat.max_le_of_le_of_le #[← bound xs[2]! b,← bound xs[3]! b]
  if ← withReducible (isDefEq a zero) then return noCost b
  if let some h ← partOf a b then return h
  throwError "need an allowance for {a} under {b}"

def settle (n : Node) (w : Expr) : MetaM Node := do
  if ← withReducible (isDefEq n.cost w) then return n
  if ← freeOfWork n.cost then return ← weaken n w (noCost w)
  weaken n w (← bound n.cost w)

def innerBound (u : Node) (w : Expr) (t : Syntax) : MetaM Node := do
  try return ← settle u w
  catch _ =>
    let ty ← mkAppM ``Nat.le #[u.cost,w]
    let h ← proveBy ty t
    weaken u w h

def closure (run : Translate) (c : Context) (e : Expr) : MetaM Node := do
  let dom := e.bindingDomain!
  let R ← shape c dom
  withLocalDeclD e.bindingName! dom fun x =>
    withLocalDeclD `y word fun y => do
      let ty ← grade R zero x y
      withLocalDeclD `h ty fun m => withLocalDeclD `self word fun self => do
        let ctx := (c.more self).push y x R zero m
        let z := e.bindingBody!.instantiate1 x
        let u ← run ctx z
        let w ← fee z
        let a ← if let some t := c.inside then innerBound u w t else settle u w
        let t ← inferType z
        let S ← mkLambdaFVars #[x] a.form
        let F ← withLocalDeclD `z t fun v => do mkLambdaFVars #[x,v] (← fee v)
        let f ← mkLambdaFVars #[x,y,m] a.proof
        let f := f.replaceFVar self (mkApp2 (mkConst ``Word.proc) a.program c.state)
        rule ``Paid.make #[R,S,F,e,a.k,a.program,c.state,f]

def tuple (c : Context) (args : Array Node) : MetaM Node := do
  let mut t ← rule ``Paid.unit #[mkConst ``Unit.unit,c.state]
  for a in args.reverse do
    t ← rule ``Paid.pair #[a.proof,t.proof]
  return t

def arity (n : Name) : MetaM Nat := do
  let a ← getConstInfo n
  let some v := a.value? | throwError "missing body for {n}"
  let rec count (x : Expr) (i : Nat) : Nat :=
    match x with
    | .lam _ _ b _ => count b (i+1)
    | _ => i
  return count v 0

def call (run : Translate) (c : Context) (x : Expr) : MetaM Node := do
  let f := x.getAppFn
  let n := f.constName!
  let a ← arity n
  let args := x.getAppArgs
  if args.size < a then return ← run c (← etaExpand x)
  let xs := args.extract 0 a
  let mut data := #[]
  for v in xs do
    if ← dataType v then data := data.push (← run c v)
  let argsCode ← tuple c data
  let mut params := xs
  for v in xs do
    if (← inferType v).isSort && !(← isProp v) then
      let A ← shape c v
      let rep ← ctor ``Shape.atGrade #[A,argsCode.k]
      params := params.push rep
  let head := mkConst (paidName n) f.constLevels!
  let prefixProof := mkApp (mkAppN head params) argsCode.k
  let proof ← withLocalDeclD `s word fun s => do
    let props ← grade argsCode.form argsCode.k argsCode.x s
    withLocalDeclD `h props fun h => do
      let mut t := mkApp prefixProof s
      let mut hyp := h
      for _ in data do
        t := mkApp t (mkProj ``And 0 hyp)
        hyp := mkProj ``And 1 hyp
      check t
      let v ← node t
      let link ← mkLambdaFVars #[s,h] t
      rule ``Paid.enter #[argsCode.proof,v.form,v.x,link]
  let expected ← shape c proof.type
  let mut w ← proof.as expected proof.x
  unless ← isDefEq proof.form expected do
    let base ← ctor ``Shape.frozen #[expected,argsCode.k]
    if ← isDefEq proof.form base then
      let w₀ ← proof.as base proof.x
      w ← rule `Diameter.Machine.Paid.thaw #[w₀.proof]
    else
      throwError "the call of {n} produced a different representation"
  for z in args.extract a args.size do
    w ← use w (← run c z)
  return w

def fixed (run : Translate) (c : Context) (x : Expr) : MetaM Node := do
  if let some a := c.stack.find? (fun e => e.x == x) then
    if a.field.isNone then
      return ← rule ``Paid.fixed #[a.form,a.x,a.k,c.state,mkNatLit a.index,a.proof]
  run c x

def selfCall (run : Translate) (c : Context) (x : Expr) (b : BackEdge) : MetaM Node := do
  let args := x.getAppArgs
  if args.size < b.argc then throwError "missing recursive parameters for {x}"
  let xs := args.extract 0 b.argc
  let mut params := xs
  let mut data := #[]
  for v in xs do
    if (← inferType v).isSort && !(← isProp v) then
      let some A := c.parameter v | throwError "recursive type changed {v}"
      params := params.push A.appArg!
    if ← dataType v then data := data.push (← fixed run c v)
  let packed ← tuple c data
  let head := mkAppN b.step params
  let inner := mkAppN x.getAppFn xs
  let output ← shape c (← inferType inner)
  let cost ← measured inner
  let proof ← withLocalDeclD `s word fun s => do
    withLocalDeclD `h (← grade packed.form packed.k packed.x s) fun h => do
      let mut t := mkApp head s
      let mut hyp := h
      for _ in data do
        t := mkApp t (mkProj ``And 0 hyp)
        hyp := mkProj ``And 1 hyp
      let link ← mkLambdaFVars #[s,h] t
      rule ``Paid.recall #[packed.proof,mkNatLit c.depth,output,inner,b.unit,b.limit,cost,link]
  let mut out := proof
  for z in args.extract b.argc args.size do
    out ← use out (← run c z)
  return out

def recordNode (run : Translate) (c : Context) (x : Expr) : MetaM (Option Node) := do
  let .const n _ := x.getAppFn | return none
  let env ← getEnv
  if let some info ← getProjectionFnInfo? n then
    let .ctorInfo ci ← getConstInfo info.ctorName | return none
    let struct := ci.induct
    if !(env.contains (shapeName struct)) then return none
    let xs := x.getAppArgs
    if xs.size < ci.numParams+1 then return some (← run c (← etaExpand x))
    let value := xs[ci.numParams]!
    let y := mkAppN x.getAppFn (xs.extract 0 (ci.numParams+1))
    let mut offset := 0
    for field in (getStructureFields env struct).extract 0 info.i do
      if keepField struct field && (← dataType (← mkProjection value field)) then offset := offset+1
    let a ← run c value
    let a ← if env.contains (struct ++ `stableShape) then do
        let some base ← unfoldDefinition? a.form | throwError "missing stable representation"
        let x ← a.as base a.x
        rule `Diameter.Machine.Paid.thaw #[x.proof]
      else pure a
    let j ← withLocalDeclD `v word fun v => do
      withLocalDeclD `h (← grade a.form a.k a.x v) fun h => do
        let mut ptr := h
        for _ in [:offset] do ptr := mkProj ``And 1 ptr
        mkLambdaFVars #[v,h] (mkProj ``And 0 ptr)
    let R ← shape c (← inferType y)
    let mut b ← rule ``Paid.extract #[a.proof,mkNatLit offset,R,y,j]
    for t in xs.extract (ci.numParams+1) xs.size do
      b ← use b (← run c t)
    return some b
  if let .ctorInfo ci ← getConstInfo n then
    if !(env.contains (shapeName ci.induct)) then return none
    let xs := x.getAppArgs
    if xs.size != ci.numParams+ci.numFields then return none
    let mut args := #[]
    for y in xs.extract ci.numParams xs.size, i in [0:ci.numFields] do
      if isStructure env ci.induct && !(keepField ci.induct (getStructureFields env ci.induct)[i]!) then continue
      if ← dataType y then args := args.push (← run c y)
    let payload ← tuple c args
    if isStructure env ci.induct then return some (← payload.view c x)
    let tag ← rule ``Paid.number #[c.state,mkNatLit ci.cidx]
    return some (← (← rule ``Paid.pair #[tag.proof,payload.proof]).view c x)
  return none

def inPaid (suffix : Name) : Name := `Diameter.Machine.Paid ++ suffix

def listOp (n : Name) : Bool :=
  [``List.map,``List.flatMap,``List.filter,``List.filterMap,``List.find?,``List.any,``List.all,
    ``List.ofFn].contains n

def traversal (run : Translate) (c : Context) (e : Expr) : MetaM Node := do
  let n := e.getAppFn.constName!
  let xs := e.getAppArgs
  let last := fun i => xs[xs.size-i-1]!
  let ofFn := n == ``List.ofFn
  let flipped := n == ``List.all || n == ``List.any
  let f := if flipped || ofFn then last 0 else last 1
  let a ← if ofFn then do
      let size ← run c (last 1)
      rule (inPaid `enumerate) #[size.proof]
    else run c (if flipped then last 1 else last 0)
  let t ← whnfD (← inferType f)
  let X := t.bindingDomain!
  let arr := a.form
  let A := arr.appArg!
  let got ← withLocalDeclD `x X fun x => do
    withLocalDeclD `v word fun v => do
      withLocalDeclD `h (← grade A a.k x v) fun h => withLocalDeclD `self word fun self => do
        let ctx := (c.more self).push v x A a.k h
        let atX := (mkApp f x).headBeta
        let val := if n == ``List.all then mkApp (mkConst ``Bool.not) atX else atX
        let u ← run ctx val
        let m := if ← freeOfWork u.cost then zero else u.cost
        let cost ← mkLambdaFVars #[x] m
        let action ← mkLambdaFVars #[x] val
        let proof ← mkLambdaFVars #[x,v,h,self] u.proof
        let type ← whnfD (← inferType val)
        let flat := n == ``List.flatMap
        let test := n == ``List.filterMap
        let key := if flat then `flat else if test then `filterMap else
          if n == ``List.map || ofFn then `map else `filter
        let mut args := #[a.proof]
        if key != `filter then
          let Y := if flat || test then type.appArg! else type
          args := args.push (← shape c Y)
        args := args ++ #[action,cost,u.k,u.program,proof]
        let w ← rule (inPaid key) args
        if m == zero then return ← rule (inPaid `freeMap) #[w.proof]
        return w
  if ofFn then return ← rule (inPaid `ofFn) #[f,got.proof]
  if n == ``List.find? then
    let z ← rule (inPaid `head) #[got.proof]
    return ← rule (inPaid `hit) #[f,a.x,z.proof]
  if flipped then
    let z ← rule (inPaid `isEmpty) #[got.proof]
    if n == ``List.all then return ← rule (inPaid `all) #[f,a.x,z.proof]
    let z ← rule ``Paid.bNot #[z.proof]
    return ← rule (inPaid `any) #[f,a.x,z.proof]
  return got

partial def translate (c : Context) (e : Expr) : MetaM Node := do
  let step := translate
  match e with
  | .mdata _ x => return ← step c x
  | .fvar .. => return ← varNode c e
  | .letE _ _ x b _ =>
    if x.headBeta.isLambda then
      try return ← binding step c e
      catch _ => return ← step c (b.instantiate1 x)
    return ← binding step c e
  | .lam .. => return ← closure step c e
  | _ =>
    let fn := e.getAppFn
    if fn.isLambda then return ← step c e.headBeta
    if fn.isFVar then
      let mut a ← varNode c fn
      for x in e.getAppArgs do a ← use a (← step c x)
      return a
    if let some b := c.loop then
      if fn.isConstOf b.fn then return ← selfCall step c e b
    if fn.isConst && [``Meter.out,``Inhabited.default,``Prod.fst,``Prod.snd,``Subtype.val,
        ``Fin.val,``Array.toList].contains fn.constName! then
      let some info ← getProjectionFnInfo? fn.constName! | throwError "missing projection"
      let n := info.numParams+1
      let vs := e.getAppArgs
      if vs.size > n then
        let mut z ← step c (mkAppN fn (vs.extract 0 n))
        for x in vs.extract n vs.size do z ← use z (← step c x)
        return z
      if vs.size < n then return ← step c (← etaExpand e)
    if fn.isConstOf ``List.erase then
      let xs := e.getAppArgs
      let f ← withLocalDeclD `y xs[0]! fun y => do
        mkLambdaFVars #[y] (mkApp4 (mkConst ``BEq.beq fn.constLevels!) xs[0]! xs[1]! y xs[3]!)
      let w ← step c (← mkAppM `Diameter.Machine.omitFirst #[f,xs[2]!])
      return ← rule (inPaid `omit) #[w.proof]
    if fn.isConstOf ``Array.empty then
      let t ← rule ``Paid.nil #[c.state,← shape c e.appArg!]
      return ← t.view c e
    -- Both panel generators at the call sites are statically known.
    -- Specialize before translation so that the cuts can carry their
    -- actual constant lookup cost.
    if fn.isConst && [`Diameter.Opening.Panel.run,`Diameter.Opening.Panel.call,
        `Diameter.Masks.mask,`Diameter.Masks.held,`Diameter.Masks.passed,
        `Diameter.Masks.touched].contains fn.constName! then
      let b ← Core.instantiateValueLevelParams (← getConstInfo fn.constName!) fn.constLevels!
      return ← (← step c (mkAppN b e.getAppArgs).headBeta).view c e
    if fn.isConstOf ``instDecidableEqFin && e.getAppNumArgs < 3 then
      return ← step c (← etaExpand e)
    if fn.isConstOf ``Meter.next then
      let args := e.getAppArgs
      let t ← inferType args[2]!
      let b ← withLocalDeclD `src t fun x => do
        let y ← ctor ``Meter.out #[x]
        mkLambdaFVars #[x] (mkApp args[3]! y).headBeta
      let v := Expr.letE `src t args[2]! b.bindingBody! false
      return ← (← step c v).view c e
    if fn.isConst && [``Option.getD,``Option.isSome,``Option.bind,``Option.map,
        ``Function.comp,``Prod.swap,``inferInstance].contains fn.constName! then
      let b ← Core.instantiateValueLevelParams (← getConstInfo fn.constName!) fn.constLevels!
      return ← (← step c (mkAppN b e.getAppArgs).headBeta).view c e
    if fn.isConst && [``instInhabitedList,``instInhabitedNat,``Int.instInhabited,
        ``instInhabitedProd,``instInhabitedPUnit,``instInhabitedBool,``instInhabitedBool.default,``_root_.instInhabitedOption,
        ``Array.instInhabited,``Pi.instInhabited,``instDecidableEqProd,``instDecidableEqSum,``forall_prop_decidable,
        ``Subtype.instDecidableEq,``bne,``List.headD,``instDecidableEqSum.decEq].contains fn.constName! then
      let b ← Core.instantiateValueLevelParams (← getConstInfo fn.constName!) fn.constLevels!
      return ← (← step c (mkAppN b e.getAppArgs).headBeta).view c e
    if fn.isConstOf ``BEq.beq then
      let args := e.getAppArgs
      if args[1]!.isAppOf ``instBEqOfDecidableEq then
        let d := mkApp2 args[1]!.appArg! args[2]! args[3]!
        return ← (← rule ``Paid.testBit #[(← step c d).proof]).view c e
    if fn.isConstOf ``Decidable.isTrue || fn.isConstOf ``Decidable.isFalse then
      let lit := if fn.isConstOf ``Decidable.isTrue then ``Bool.true else ``Bool.false
      return ← (← rule ``Paid.bit #[c.state,mkConst lit]).view c e
    if fn.isConstOf ``Subtype.casesOn then
      let args := e.getAppArgs
      let x := args[3]!
      let y := mkApp2 args[4]! (← mkAppM ``Subtype.val #[x]) (← mkAppM ``Subtype.property #[x])
      return ← (← step c y.headBeta).view c e
    if fn.isConstOf ``Eq.ndrec || fn.isConstOf ``Eq.rec then
      let xs := e.getAppArgs
      let dep := fn.isConstOf ``Eq.rec
      let T := xs[2]!
      let B ← withLocalDeclD `y xs[0]! fun y => do
        if dep then
          withLocalDeclD `eqn (← mkEq xs[1]! y) fun h => do
            mkLambdaFVars #[y,h] (← shape c (mkApp2 T y h).headBeta)
        else mkLambdaFVars #[y] (← shape c (mkApp T y).headBeta)
      let name := if dep then `replace else `transport
      let z ← rule (inPaid name) #[T,B,xs[5]!, (← step c xs[3]!).proof]
      let mut a := z
      for t in xs.extract 6 xs.size do a ← use a (← step c t)
      return a
    if fn.isConstOf ``List.getLast? || fn.isConstOf ``List.dropLast then
      let a ← step c e.appArg!
      let b ← rule ``Paid.length #[a.proof]
      let d ← rule ``Paid.nsub #[b.proof,(← rule ``Paid.number #[c.state,mkNatLit 1]).proof]
      if fn.isConstOf ``List.getLast? then
        let t ← rule ``Paid.getOpt #[a.proof,d.proof]
        return ← rule (inPaid `lastOpt) #[t.proof]
      let t ← rule ``Paid.take #[d.proof,a.proof]
      return ← rule (inPaid `popLast) #[t.proof]
    if fn.isConstOf ``HAppend.hAppend && e.getAppArgs[0]!.isAppOf ``Array then
      let a ← rule ``Paid.toList #[(← step c e.getAppRevArgs[1]!).proof]
      let b ← rule ``Paid.toList #[(← step c e.appArg!).proof]
      let t ← rule ``Paid.join #[a.proof,b.proof]
      return ← rule (inPaid `concat) #[t.proof]
    if fn.isConstOf ``Nat.ble || fn.isConstOf ``Nat.beq then
      let a ← step c e.getAppRevArgs[1]!
      let b ← step c e.appArg!
      let k := if fn.isConstOf ``Nat.ble then ``Paid.nle else ``Paid.neq
      return ← (← rule k #[a.proof,b.proof]).view c e
    if fn.isConst && listOp fn.constName! then return ← traversal step c e
    if fn.isConstOf ``List.attach then return ← rule (inPaid `attach) #[(← step c e.appArg!).proof]
    if fn.isConstOf ``List.head? then return ← rule (inPaid `head) #[(← step c e.appArg!).proof]
    if fn.isConstOf ``List.isEmpty then return ← rule (inPaid `isEmpty) #[(← step c e.appArg!).proof]
    if fn.isConstOf ``id then
      if e.getAppNumArgs < 2 then return ← step c (← etaExpand e)
      return ← step c e.getAppArgs[1]!
    if fn.isConst && fn.constName!.toString.contains "._sparseCasesOn_" then
      return ← sparse step c e
    if fn.isConst && (fn.constName!.toString.contains ".match_" || (← isMatcherApp e)) then
      let b ← Core.instantiateValueLevelParams (← getConstInfo fn.constName!) fn.constLevels!
      let a ← step c (mkAppN b e.getAppArgs).headBeta
      return ← withTransparency .all (a.view c e)
    if fn.isConst && fn.constName! == fn.constName!.getPrefix ++ `casesOn then
      return ← inspect step c e
    if fn.isConstOf ``ite then return ← conditional step c e false
    if fn.isConstOf ``dite then return ← conditional step c e true
    if let some a ← primitive step c e then return a
    if let some a ← recordNode step c e then return a
    if fn.isConst && (← getEnv).contains (paidName fn.constName!) then
      let name := fn.constName!
      if [`Diameter.Meter.array,`Diameter.Meter.batch,`Diameter.Meter.gatherAll,`Diameter.Wide.build,`Diameter.Wide.gather].contains name then
        try
          return ← call step c e
        catch _ =>
          let b ← Core.instantiateValueLevelParams (← getConstInfo name) fn.constLevels!
          return ← (← step c (mkAppN b e.getAppArgs).headBeta).view c e
      return ← call step c e
    throwError "no program for {fn} in {e}"

end Diameter.Machine.Builder
