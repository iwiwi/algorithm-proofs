module
public import Reach.DepthTables

@[expose] public section

/-! Uniform projections and word operations for layout construction. The head and tail identifiers are read from each scanned occurrence. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A : I → State} {Z : I → Call} {B : I → Nat} {G : I → Wave.Arcs}
  {V : I → List Nat}

theorem readNote (t : Quick Γ A) (x : Quick Γ B) :
    Quick Γ (fun i => note (A i) (B i)) :=
  (t.first.get x).getD ((constant _ 0).pair (pair0 _))

theorem readPre (t : Quick Γ A) (x : Quick Γ B) :
    Quick Γ (fun i => pre (A i) (B i)) := (readNote t x).second.first

theorem readPost (t : Quick Γ A) (x : Quick Γ B) :
    Quick Γ (fun i => post (A i) (B i)) := (readNote t x).second.second

theorem readPar (t : Quick Γ A) (x : Quick Γ B) :
    Quick Γ (fun i => par (A i) (B i)) := (readNote t x).first

theorem square (b : Quick Γ B) : Quick Γ (fun i => quad (B i)) := b.mul b

theorem readBack (t : Quick Γ A) (z : Quick Γ Z) :
    Quick Γ (fun i => isBack (A i) (Z i)) :=
  ((readPre t z.second).lt (readPre t z.first)).both ((readPar t z.first).eqNat z.second).neg

theorem readBranch (t : Quick Γ A) (z : Quick Γ Z) :
    Quick Γ (fun i => isBranch (A i) (Z i)) :=
  (((readPre t z.first).lt (readPre t z.second)).both
    ((readPar t z.second).eqNat z.first)).orElse (readBack t z)

theorem readLeaf (t : Quick Γ A) (z : Quick Γ Z) :
    Quick Γ (fun i => leafData (A i) (Z i)) :=
  (z.first.code z.second).pair
    (((square (readPre t z.first)).add (readPre t z.second)).pair (readPre t z.second))

theorem readArm (t : Quick Γ A) (z : Quick Γ Z) :
    Quick Γ (fun i => armData (A i) (Z i)) := by
  have x := readPre t z.first
  have y := readPre t z.second
  have u := (square x).add y
  have v := (x.lt y).ifTrue ((square y).pair (square (readPost t z.second))) (u.pair u)
  exact ((z.first.code z.second).pair (x.pair v)).congr (by
    intro i; simp [armData,token])

theorem makeB (t : Quick Γ A) (e : Quick Γ G) :
    Makes Γ (fun i => tableB (A i) (G i)) (fun i => (G i).length) :=
  e.chooseMap (p:=fun i => isBranch (A i)) (m:=fun i => armData (A i))
    (fun _ _ _ w _ u => readBranch (w.get t) u)
    (fun _ _ _ w _ u => readArm (w.get t) u)

theorem makeE (t : Quick Γ A) (e : Quick Γ G) :
    Makes Γ (fun i => tableE (A i) (G i)) (fun i => (G i).length) :=
  e.chooseMap (p:=fun i => isBack (A i)) (m:=fun i => leafData (A i))
    (fun _ _ _ w _ u => readBack (w.get t) u)
    (fun _ _ _ w _ u => readLeaf (w.get t) u)

end Reach.DF
