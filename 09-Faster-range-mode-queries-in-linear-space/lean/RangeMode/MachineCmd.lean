module

public import RangeMode.MachineExp

@[expose] public section

namespace RangeMode.Machine
open RAM

inductive Cmd where
  | skip
  | set (i : Nat) (e : Exp)
  | write (a e : Exp)
  | seq (a b : Cmd)
  | cond (x y : Exp) (yes no : Cmd)
  | loop (x y : Exp) (body : Cmd)

def jump (target : Nat) := Instr.branchLE 0 0 target

def pair (x y : Exp) := x.code 0 ++ y.code 1

def test (x y : Exp) (target : Nat) := pair x y ++ [.branchLE (temp 0) (temp 1) target]

def tests (x y : Exp) := (pair x y).length+1

def Cmd.cost : Cmd → Nat
  | .skip => 0
  | .set _ x => (x.code 0).length+1
  | .write a e => tests a e
  | .seq c d => c.cost + d.cost
  | .cond x y c d => tests x y + (d.cost+1) + c.cost
  | .loop x y c => tests y x + c.cost + 1

def Cmd.code (i : Nat) : Cmd → Program
  | .skip => []
  | .set d x => x.code 0 ++ [copy (user d) (temp 0)]
  | .write a e => pair a e ++ [.store (temp 0) (temp 1)]
  | .seq c d => c.code i ++ d.code (i+c.cost)
  | .cond x y c d =>
    let j := i + tests x y
    let k := j + (d.cost+1)
    test x y k ++ ((d.code j ++ [jump (k+c.cost)]) ++ c.code k)
  | .loop x y c =>
    let j := i + tests y x
    test y x (j+c.cost+1) ++ (c.code j ++ [jump i])

theorem test_length (x y : Exp) (target : Nat) : (test x y target).length = tests x y := by
  simp [test,tests]

theorem Cmd.length (c : Cmd) (i : Nat) : (c.code i).length = c.cost := by
  induction c generalizing i <;> simp only [code,cost,List.length_append,
    List.length_cons,List.length_nil,test_length, *] <;> first | rfl | omega

/-- A budget counts assignments, memory writes and evaluations of branch guards.
Every step is simulated by at most the (constant) code length of the command. -/
inductive Exec (M : Nat) : Cmd → Tape → Tape → Tape → Tape → Nat → Prop
  | skip {r m} : Exec M .skip r m r m 0
  | set {r m i e} (ok : Exp.ok M r m e) : Exec M (.set i e) r m (put r i (e.val r m)) m 1
  | write {r m a e} (ha : Exp.ok M r m a) (hs : a.val r m < M) (he : Exp.ok M r m e) :
      Exec M (.write a e) r m r (put m (a.val r m) (e.val r m)) 1
  | seq {c d r m a b u v t k} (hc : Exec M c r m a b t) (hd : Exec M d a b u v k) :
      Exec M (.seq c d) r m u v (t+k)
  | yes {x y c d r m u v t} (hx : Exp.ok M r m x) (hy : Exp.ok M r m y)
      (h : x.val r m ≤ y.val r m) (hc : Exec M c r m u v t) :
      Exec M (.cond x y c d) r m u v (1+t)
  | no {x y c d r m u v t} (hx : Exp.ok M r m x) (hy : Exp.ok M r m y)
      (h : y.val r m < x.val r m) (hd : Exec M d r m u v t) :
      Exec M (.cond x y c d) r m u v (1+t)
  | done {x y c r m} (hx : Exp.ok M r m x) (hy : Exp.ok M r m y)
      (h : y.val r m ≤ x.val r m) : Exec M (.loop x y c) r m r m 1
  | more {x y c r m a b u v t k} (hx : Exp.ok M r m x) (hy : Exp.ok M r m y)
      (h : x.val r m < y.val r m) (hc : Exec M c r m a b t)
      (hd : Exec M (.loop x y c) a b u v k) :
      Exec M (.loop x y c) r m u v (1+t+k)
  | le {c r m u v t k} (h : Exec M c r m u v t) (hk : t ≤ k) : Exec M c r m u v k

end RangeMode.Machine
