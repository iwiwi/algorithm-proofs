module

public meta import Diameter.Machine.Lift

public meta section

/-!
# Emitting closed programs and their universal evaluation lemmas
-/

namespace Diameter.Machine.Builder

open Lean Meta Elab Command

abbrev Input := Context → Expr → Array Expr → MetaM Unit

def parameters (xs : List Expr) (c : Context) (a : Array Expr)
    (next : Context → Array Expr → MetaM Unit) : MetaM Unit := do
  match xs with
  | [] => next c a
  | x::rest =>
    if (← inferType x).isSort && !(← isProp x) then
      let t := mkArrow x (← mkArrow word (mkSort Level.zero))
      withLocalDeclD `R (← t) fun r => do
        let rep ← ctor ``Shape.base #[r]
        parameters rest {c with params := (x,rep)::c.params} (a.push r) next
    else parameters rest c a next

def inputs (xs : List Expr) (c : Context) (k : Expr) (a : Array Expr) (next : Input) :
    MetaM Unit := do
  match xs with
  | [] => next c k a
  | x::rest =>
    if ← dataType x then
      let i := c.stack.length
      let R ← shape c (← inferType x)
      let p ← grade R k x (pos c.state i)
      withLocalDeclD `h p fun h => do
        let entry : Entry := ⟨x,R,k,i,h,none⟩
        inputs rest {c with stack := entry::c.stack} k (a.push h) next
    else inputs rest c k a next

def withInputs (xs : Array Expr) (next : Input) : MetaM Unit := do
  withLocalDeclD `k (mkConst ``Nat) fun k =>
    withLocalDeclD `s word fun s =>
      parameters xs.toList {state := s} xs fun c a =>
        inputs xs.toList c k (a.push k |>.push s) next

def emitDef (n : Name) (us : List Name) (type val : Expr) : MetaM Unit := do
  if val.hasFVar || val.hasMVar then throwError "{n} is not closed\n{val}"
  let decl := Declaration.defnDecl {
    name := n,levelParams := us,type := type,value := val,hints := .regular 1,safety := .safe}
  addDecl decl (forceExpose:=true)
  compileDecl decl

def emitThm (n : Name) (us : List Name) (typ pf : Expr) : MetaM Unit := do
  if pf.hasSorry then throwError "incomplete arithmetic proof for {n}"
  if pf.hasFVar || pf.hasMVar then throwError "{n} has an open proof\n{pf}"
  if typ.hasFVar || typ.hasMVar then throwError "{n} has an open type\n{typ}"
  addDecl (.thmDecl {name := n,levelParams := us,type := typ,value := pf})

def closeCharge (xs : Array Expr) (x : Node) (w : Expr) (tactic : Syntax) : MetaM Node := do
  let h ← mkAppM ``Nat.le #[x.cost,w]
  let goal ← mkForallFVars xs h
  let z ← withLCtx {} {} (proveBy goal tactic)
  weaken x w (mkAppN z xs)

def emit (n : Name) (pay : Option Syntax := none) (raw := false)
    (inside : Option Syntax := none) : MetaM Unit := do
  let a ← getConstInfo n
  let some v := a.value? | throwError "no body for {n}"
  let us := a.levelParams
  lambdaTelescope v fun xs b => do
    let goal := mkAppN (mkConst n (us.map Level.param)) xs
    withInputs xs fun c k args => do
      let x ← translate {c with inside := inside} b
      let R ← shape c (← inferType goal)
      let W₀ ← fee goal
      let W ← if pay.isSome then pure W₀ else do
        if ← freeOfWork x.cost then pure zero else
          pure (if W₀ == zero || raw then x.cost else W₀)
      let p ← if let some t := pay then closeCharge xs x (← fee b) t else settle x W
      let co := programName n
      let rate := rateName n
      let prog ← instantiateMVars p.program
      let scale ← mkLambdaFVars #[k] p.k
      emitDef co [] code prog
      emitDef rate [] (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) scale
      let tp ← ctor ``Paid #[R,goal,mkApp (mkConst rate) k,mkConst co,c.state,W,mkConst ``emptyBill]
      let pf ← mkLambdaFVars args p.proof
      let spec ← mkForallFVars args tp
      emitThm (paidName n) us (← instantiateMVars spec) (← instantiateMVars pf)

elab "realize_raw " id:ident : command => do
  liftTermElabM do emit (← realizeGlobalConstNoOverloadWithInfo id) (raw:=true)

elab "realize_closures " id:ident " by " t:tacticSeq : command => do
  liftTermElabM do emit (← realizeGlobalConstNoOverloadWithInfo id) (inside:=some t)

elab "realize_charged " id:ident " via " t:tacticSeq " finally " tt:tacticSeq : command => do
  liftTermElabM do emit (← realizeGlobalConstNoOverloadWithInfo id) (some tt) (inside:=some t)

/-- Replace the semantic implementation by an extensionally equal one.
The agreement lemma covers the output and the entire meter. -/
def transfer (n impl eqn : Name) : MetaM Unit := do
  let a ← getConstInfo (paidName impl)
  let us := a.levelParams
  let ls := us.map Level.param
  forallTelescope a.type fun xs _ => do
    let h := mkAppN (mkConst (paidName impl) ls) xs
    let p ← node h
    let args := p.x.getAppArgs
    let agree := mkAppN (mkConst eqn ls) args
    let lhs := mkAppN (mkConst n ls) args
    let target ← withLocalDeclD `ans p.type fun x => do
      mkLambdaFVars #[x] (← ctor ``Paid #[p.form,x,p.k,p.program,p.state,← fee x,p.debt])
    let v ← mkEqMP (← mkCongrArg target agree) h
    let paid ← ctor ``Paid #[p.form,lhs,p.k,p.program,p.state,← fee lhs,p.debt]
    let spec ← mkForallFVars xs paid
    let pf ← mkLambdaFVars xs v
    emitThm (paidName n) us (← instantiateMVars spec) (← instantiateMVars pf)

elab "realize_as " id:ident " by " impl:ident " using " eqn:ident : command => do
  liftTermElabM do
    transfer (← realizeGlobalConstNoOverloadWithInfo id)
      (← realizeGlobalConstNoOverloadWithInfo impl) (← realizeGlobalConstNoOverloadWithInfo eqn)

elab "realize_program_with " id:ident " by " t:tacticSeq : command => do
  liftTermElabM do emit (← realizeGlobalConstNoOverloadWithInfo id) (some t)

elab "realize_program " id:ident : command => do
  liftTermElabM do emit (← realizeGlobalConstNoOverloadWithInfo id)

end Diameter.Machine.Builder

namespace Diameter.Machine.Builder

open Lean Meta Elab Command

def shapeParams (xs : List Expr) (c : Context) (a : Array Expr)
    (next : Context → Array Expr → MetaM Unit) : MetaM Unit := do
  match xs with
  | [] => next c a
  | x::rest =>
    if (← inferType x).isSort && !(← isProp x) then
      let t ← ctor ``Shape #[x]
      withLocalDeclD `R t fun r => do
        shapeParams rest {c with params := (x,r)::c.params} (a.push r) next
    else shapeParams rest c a next

def record (n : Name) : MetaM Unit := do
  let env ← getEnv
  unless isStructure env n do throwError "not a record {n}"
  let ci ← getConstInfo n
  let us := ci.levelParams
  forallTelescope ci.type fun xs _ => do
    let t := mkAppN (mkConst n (us.map Level.param)) xs
    shapeParams xs.toList {state := nil} xs fun c args =>
      withLocalDeclD `a t fun x => do
        let mut tail ← ctor ``Shape.blank #[t]
        for key in (getStructureFields env n).reverse do
          unless keepField n key do continue
          let p ← mkProjection x key
          if ← dataType p then
            let b ← inferType p
            let r ← shape c b
            let B ← mkLambdaFVars #[x] b
            let R ← mkLambdaFVars #[x] r
            let f ← mkLambdaFVars #[x] p
            tail ← ctor ``Shape.fields #[B,R,f,tail]
        let body ← mkLambdaFVars args tail
        let type ← inferType body
        emitDef (shapeName n) us type body

elab "realize_record " id:ident : command => do
  liftTermElabM do record (← realizeGlobalConstNoOverloadWithInfo id)

end Diameter.Machine.Builder

namespace Diameter.Machine.Builder

open Lean Meta Elab Command

structure Family where
  contract : Expr
  uniform : Expr
  tracked : Expr
  post : Expr
  amount : Expr
  params : Array Expr

def family (c : Context) (k : Expr) (args : Array Expr) (value R : Expr) : MetaM Family := do
  let params := args.filter (· != k)
  let post ← ctor ``Shape.atGrade #[R,zero,value]
  let amount ← measured value
  let xs := #[c.state,post,amount]
  let task := mkConst ``Task
  let Q ← withLocalDeclD `F task fun F => do
    mkLambdaFVars #[F] (← mkForallFVars params (mkAppN F xs))
  let tracked ← withLocalDeclD `F task fun F =>
    withLocalDeclD `h (mkApp Q F) fun h => mkLambdaFVars #[F,h] (mkAppN h params)
  let uniform ← withLocalDeclD `F task fun F => do
    let bound ← withLocalDeclD `x word fun x => do
      withLocalDeclD `P (← mkArrow word (mkSort .zero)) fun P =>
        withLocalDeclD `w (mkConst ``Nat) fun w => do
          let ac ← ctor ``Tracked #[Q,x,P,w]
          mkForallFVars #[x,P,w] (← mkArrow ac (mkApp3 F x P w))
    withLocalDeclD `H bound fun H => do
      let term := mkApp (mkAppN H xs) tracked
      mkLambdaFVars #[F,H] (← mkLambdaFVars params term)
  return ⟨Q,uniform,tracked,post,amount,params⟩


def implement (n : Name) (params : Array Expr) (c : Context) (fam : Family) (R lhs rhs eq : Expr)
    (tac : Syntax) : MetaM Expr := do
  let pureLoop ← hasCounter lhs
  let amount ← if pureLoop then pure fam.amount else fee rhs
  withLocalDeclD `self word fun self =>
    withLocalDeclD `U (mkConst ``Nat) fun unit => do
      let cond ← ctor ``Earlier #[fam.contract,self,unit,amount]
      withLocalDeclD `ih cond fun ih => do
        let back : BackEdge := ⟨n,params.size,unit,amount,ih⟩
        let context := { c.more self with depth := 0,loop := some back }
        let raw ← translate context rhs
        let a ← raw.as R rhs
        let obligation ← ctor ``Safe #[amount,a.cost,a.debt,unit]
        let inputs := params.push unit
        let statement ← mkForallFVars inputs obligation
        let tc ← withLCtx {} {} (proveBy statement tac)
        let good := mkAppN tc inputs
        let bound ← ctor ``charge #[a.k]
        let billed := a.proof.replaceFVar unit bound
        let good := good.replaceFVar unit bound
        let fixedOutput ← projectZero R a.k rhs
        let frame ← ctor ``Paid.frame #[billed,amount,good,fixedOutput]
        let step ← mkLambdaFVars #[self,ih] (← instantiateMVars frame) (usedOnly:=false)
        let step := step.replaceFVar unit bound
        let spec ← withLocalDeclD `answer (← inferType rhs) fun x => do
          let price ← if pureLoop then pure fam.amount else fee x
          let P ← ctor ``Shape.atGrade #[R,zero,x]
          let ty ← withLocalDeclD `proc word fun f => do
            let earlier ← ctor ``Earlier #[fam.contract,f,bound,price]
            let budget ← mkAppM ``Nat.mul #[bound,price]
            let target ← ctor ``Frame #[a.program,wordPair f c.state,P,budget]
            mkForallFVars #[f] (← mkArrow earlier target)
          mkLambdaFVars #[x] ty
        let lifted ← mkEqMPR (← mkCongrArg spec eq) step
        let all ← mkLambdaFVars fam.params lifted
        let paid ← rule ``recursive #[fam.contract,a.program,bound,fam.uniform,all,
          c.state,R,lhs,fam.amount,fam.tracked]
        return paid.proof

def emitRec (n : Name) (tac : Syntax) : MetaM Unit := do
  let some eqn ← getUnfoldEqnFor? n | throwError "no unfolding equation for {n}"
  let a ← getConstInfo eqn
  let us := a.levelParams
  forallTelescope a.type fun xs body => do
    let some (_,lhs,rhs) := body.eq? | throwError "invalid equation for {n}"
    let eq := mkAppN (mkConst eqn (us.map Level.param)) xs
    withInputs xs fun c k args => do
      let R ← shape c (← inferType lhs)
      let fam ← family c k args lhs R
      let proof ← implement n xs c fam R lhs rhs eq tac
      let p ← node proof
      let co := programName n
      let rate := rateName n
      let prog ← instantiateMVars p.program
      let scale ← mkLambdaFVars #[k] p.k
      emitDef co [] code prog
      emitDef rate [] (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) scale
      let tp ← ctor ``Paid #[R,lhs,mkApp (mkConst rate) k,mkConst co,c.state,
        fam.amount,mkConst ``emptyBill]
      let pf ← mkLambdaFVars args p.proof
      let spec ← mkForallFVars args tp
      emitThm (paidName n) us (← instantiateMVars spec) (← instantiateMVars pf)

elab "realize_rec " id:ident " by " t:tacticSeq : command => do
  liftTermElabM do emitRec (← realizeGlobalConstNoOverloadWithInfo id) t

end Diameter.Machine.Builder
