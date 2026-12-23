module

public meta import Diameter.Machine.Operators

public meta section

/-!
# Elimination of a constructor

We compile all alternatives. The proof for each alternative identifies
the tag and every payload projection. In particular, code selection
cannot depend on an erased proof.
-/

namespace Diameter.Machine.Builder

open Lean Meta

structure Pattern where
  kind : Name
  tags : Array Name

def patternOf (n : Name) : MetaM Pattern := do
  if n == ``List then return ⟨``Kind.list,#[``Split.nil,``Split.cons]⟩
  if n == ``Option then return ⟨``Kind.option,#[``Split.noneCase,``Split.someCase]⟩
  if n == ``Sum then return ⟨``Kind.sum,#[``Split.inl,``Split.inr]⟩
  if n == ``Nat then return ⟨``Kind.nat,#[``Split.zero,``Split.succ]⟩
  if n == ``Int then return ⟨``Kind.int,#[``Split.nonneg,``Split.negative]⟩
  if n == ``Prod then return ⟨``Kind.prod,#[``Split.pair]⟩
  if n == ``Bool then return ⟨``Kind.bit,#[``Split.falseCase,``Split.trueCase]⟩
  if isStructure (← getEnv) n then return ⟨``Kind.record,#[]⟩
  if (← getEnv).contains (shapeName n) then return ⟨``Kind.tagged,#[]⟩
  throwError "no machine constructor view of {n}"

structure Alternative where
  k : Expr
  code : Expr
  cost : Expr
  debt : Expr
  free : Bool
  clear : Bool
  proof : Expr
  tag : Expr
  arity : Nat
  deriving Inhabited

def component (value : Expr) (args : Array Expr) : MetaM Expr :=
  mkLambdaFVars args value

def compileAlternative (run : Translate) (c : Context) (a : Node) (typ : Expr)
    (fmt : Pattern) (i : Nat) (name : Name) (action : Expr) : MetaM Alternative := do
  let root := mkAppN (mkConst name typ.getAppFn.constLevels!) typ.getAppArgs
  forallTelescope (← inferType root) fun xs _ => do
    let row := mkAppN root xs
    withLocalDeclD `path (← mkEq a.x row) fun path =>
      withLocalDeclD `v word fun v => do
        let hyp ← grade a.form a.k row v
        withLocalDeclD `h hyp fun h => do
          let payload := mkProj ``Prod 1 (mkApp2 (mkConst ``Kind.opening) v (mkConst fmt.kind))
          let mut ctx := c.more payload
          let mut tag ← mkEqRefl zero
          let mut fields := h
          if !fmt.tags.isEmpty then
            let fact ← ctor fmt.tags[i]! #[h]
            tag := mkProj ``And 0 fact
            fields := mkProj ``And 1 fact
          if fmt.kind == ``Kind.tagged && fmt.tags.isEmpty then
            tag ← ctor ``tagValue #[mkProj ``And 0 h]
            fields := mkProj ``And 1 h
          let mut j := 0
          for x in xs do
            if ← dataType x then
              let form ← shape c (← inferType x)
              let pr := mkProj ``And 0 fields
              let e : Entry := ⟨x,form,a.k,0,pr,some j⟩
              ctx := {ctx with stack := e::ctx.stack}
              fields := mkProj ``And 1 fields
              j := j+1
          let out ← run ctx (mkAppN action xs).headBeta
          let binds := xs ++ #[path,v,h]
          return ⟨out.k,out.program,← component out.cost xs,← component out.debt xs,
            ← isDefEq out.cost zero, ← isDefEq out.debt (mkConst ``emptyBill),
            ← component out.proof binds,← component tag binds, binds.size⟩

def chooseFn (head : Name) (t : Expr) (u : Level) (T z : Expr) (fs : Array Expr) : Expr :=
  let op := mkConst head (u :: t.getAppFn.constLevels!)
  mkAppN (mkAppN op t.getAppArgs) (#[T,z] ++ fs)

def whole (m : Name) (t : Expr) (xs : Array Alternative) (d : Bool) : MetaM Expr := do
  withLocalDeclD `z t fun z => do
    if xs.all (fun x => if d then x.clear else x.free) then
      return ← mkLambdaFVars #[z] (if d then mkConst ``emptyBill else zero)
    let h ← mkLambdaFVars #[z] (mkConst (if d then ``Bill else ``Nat))
    let v := chooseFn m t (.succ .zero) h z (xs.map (fun x => if d then x.debt else x.cost))
    mkLambdaFVars #[z] v

def totalGrade (xs : Array Alternative) : Expr :=
  xs.foldr (fun a t => mkApp2 (mkConst ``plus) a.k t) zero

def raiseGrade (xs : Array Alternative) (i : Nat) : MetaM Expr := do
  let rest := totalGrade (xs.extract (i+1) xs.size)
  let mut h ← ctor ``plus.left #[xs[i]!.k,rest]
  for j in (List.range i).reverse do
    let f ← ctor ``plus.right #[xs[j]!.k,totalGrade (xs.extract (j+1) xs.size)]
    h ← ctor ``Nat.le_trans #[h,f]
  return h

def forArm (arms : Expr) (i : Nat) (xs : Array Alternative) : MetaM Expr := do
  let a := xs[i]!
  lambdaTelescope a.proof fun args pf => do
    if args.size != a.arity then throwError "extra alternatives"
    let eq := (mkAppN a.tag args).headBeta
    let tag := (← inferType eq).getAppArgs[1]!
    let on ← mkEqRefl (← mkSome code a.code)
    let r ← ctor ``arm #[arms,mkNatLit i,tag,eq,pf,totalGrade xs,← raiseGrade xs i,on]
    mkLambdaFVars args r

def buildDecision (c : Context) (a : Node) (t output B : Expr) (head : Name)
    (f : Expr) (parts : Array Alternative) : MetaM Node := do
  let fmt ← patternOf t.getAppFn.constName!
  let arms ← mkListLit code (parts.toList.map Alternative.code)
  let k := totalGrade parts
  let m ← whole head t parts false
  let n ← whole head t parts true
  let kind := mkConst fmt.kind
  let branches ← (Array.range parts.size).mapM fun i => forArm arms i parts
  let elim ← withLocalDeclD `x t fun x => do
    let motive ← withLocalDeclD `v word fun v => do
      let info := mkApp2 (mkConst ``Kind.opening) v kind
      let tag := mkProj ``Prod 0 info
      let state := wordPair (mkProj ``Prod 1 info) c.state
      let target ← ctor ``Arm #[arms,tag,state,mkApp B x,mkApp f x,k,mkApp m x,mkApp n x]
      let qt ← mkArrow (← grade a.form a.k x v) target
      let inner ← mkForallFVars #[v] qt
      mkLambdaFVars #[x] (← mkArrow (← mkEq a.x x) inner)
    let term := chooseFn head t .zero motive x branches
    mkLambdaFVars #[x] term
  rule ``Paid.choose #[a.proof,kind,arms,output,B,f,m,n,k,elim]

def inspect (run : Translate) (c : Context) (e : Expr) : MetaM Node := do
  let head := e.getAppFn.constName!
  let name := head.getPrefix
  let .inductInfo ind ← getConstInfo name | throwError "missing inductive for {head}"
  let fmt ← patternOf name
  let vs := e.getAppArgs
  let j := ind.numParams+1
  let a ← run c vs[j]!
  let t := mkAppN (mkConst name e.getAppFn.constLevels!.tail!) (vs.extract 0 ind.numParams)
  let output := vs[j-1]!
  let B ← withLocalDeclD `x t fun x => do
    mkLambdaFVars #[x] (← shape c (mkApp output x).headBeta)
  let mut parts := #[]
  for i in [:ind.ctors.length] do
    let piece ← compileAlternative run c a t fmt i ind.ctors[i]! vs[j+1+i]!
    parts := parts.push piece
  let f ← withLocalDeclD `x t fun x => do
    mkLambdaFVars #[x] (mkAppN e.getAppFn (vs.set! j x))
  buildDecision c a t output B head f parts

/-- A sparse eliminator abstracts the unselected constructors over
one proof of a tag test. Specialize that function separately for each
possible tag. The selector and the result are the original terms. -/
def sparse (run : Translate) (c : Context) (e : Expr) : MetaM Node := do
  let vs := e.getAppArgs
  let mut j := 0
  for v in vs, i in [:vs.size] do
    let ty ← inferType v
    if ty.isForall && ty.bindingBody!.isSort then
      j := i+1
      break
  if j == 0 then throwError "missing motive in {e}"
  let t ← whnfD (← inferType vs[j]!)
  let name := t.getAppFn.constName!
  let .inductInfo ind ← getConstInfo name | throwError "expected an inductive value"
  let fmt ← patternOf name
  let a ← run c vs[j]!
  let output := vs[j-1]!
  let B ← withLocalDeclD `x t fun x => do
    mkLambdaFVars #[x] (← shape c (mkApp output x).headBeta)
  let head := name ++ `casesOn
  let f ← withLocalDeclD `x t fun x => do
    let partialTerm := mkAppN e.getAppFn ((vs.set! j x).pop)
    let base ← whnfD (← inferType partialTerm)
    let typ ← whnfD base.bindingDomain!
    let last := vs.back!.headBeta
    unless last.isLambda do throwError "missing default branch {last}"
    let alt := last.updateLambdaE! typ.bindingDomain! last.bindingBody!
    mkLambdaFVars #[x] (mkApp partialTerm alt)
  let body ← Core.instantiateValueLevelParams (← getConstInfo e.getAppFn.constName!)
    e.getAppFn.constLevels!
  let mut parts := #[]
  for i in [:ind.ctors.length] do
    let name := ind.ctors[i]!
    let root := mkAppN (mkConst name t.getAppFn.constLevels!) t.getAppArgs
    let action ← forallTelescope (← inferType root) fun xs _ => do
      let term := (mkApp f (mkAppN root xs)).headBeta
      let reduced ← withConfig (fun s => {s with zeta := false, zetaDelta := false, zetaHave := false}) <| whnfCore (mkAppN body term.getAppArgs).headBeta
      mkLambdaFVars xs reduced
    parts := parts.push (← compileAlternative run c a t fmt i name action)
  buildDecision c a t output B head f parts

end Diameter.Machine.Builder
