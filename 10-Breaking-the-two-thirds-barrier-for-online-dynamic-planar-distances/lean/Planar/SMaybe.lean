module
public import Planar.SSplit
public import Planar.QHeapCost

@[expose] public section

namespace Planar.SCPU

open Cell
universe u v

def token : Option Nat → Cell
  | none => .nil
  | some i => nat i

namespace Ctx
variable {I : Type u} {J : Type v} {G : Ctx I} {H : Ctx J} {f : J → I}
    {x y z : I → Option Nat} {i j : I → Nat} {p : I → Bool} {v : I → Cell}

structure Opt (G : Ctx I) (x : I → Option Nat) : Prop where
  rep : G.Fast (fun w => token (x w))
  bound : G.Count (fun w => (x w).getD 0)

theorem Opt.pull (h : G.Opt x) (k : Access G H f) : H.Opt (fun i => x (f i)) :=
  ⟨h.rep.pull k,h.bound.pull k⟩
theorem Opt.ext (h : G.Opt x) (y : I → Cell) : (G.extend y).Opt x :=
  ⟨h.rep.ext y,h.bound⟩

theorem Opt.eq (h : G.Opt x) (e : ∀ t, x t = y t) : G.Opt y := funext e ▸ h

theorem Opt.present (h : G.Opt x) : G.Test (fun w => (x w).isSome) :=
  h.rep.empty.neg.same (by intro w;cases x w <;> rfl)

theorem Opt.num (h : G.Opt x) : G.Idx (fun w => (x w).getD 0) :=
  ⟨(cond h.present h.rep (Idx.const _ 0).1).same
    (by intro w;dsimp only; cases x w <;> rfl),h.bound⟩

theorem Idx.some (a : G.Idx i) : G.Opt (fun w => some (i w)) :=
  ⟨a.1,a.2⟩

theorem Opt.none (G : Ctx I) : G.Opt (fun _ => none) := ⟨G.null,Count.const _ 0⟩

theorem Opt.choose (p₁ : G.Test p) (h : G.Opt x) (k : G.Opt y) :
    G.Opt (fun w => if p w then x w else y w) :=
  ⟨(cond p₁ h.rep k.rep).same (by intro i;split <;> rfl),
    (h.bound.add k.bound).mono (by intro i;split <;> omega)⟩

end Ctx

namespace Tree
open Planar.QMinimum (Tree)

def store : Tree → Cell
  | .void => nil
  | .tip i => nat i
  | .node c l r => pair (nat c) (pair (store l) (store r))

def bound : Tree → Nat
  | .void => 0
  | .tip i => i
  | .node c l r => max c (max (bound l) (bound r))

def split : Tree → Bool
  | .node .. => true
  | _ => false

def cut : Tree → Nat
  | .node c .. => c
  | _ => 0

theorem store_left (t : Tree) : (store t).tail.head = store t.left := by cases t <;> rfl
theorem store_right (t : Tree) : (store t).tail.tail = store t.right := by cases t <;> rfl
theorem cut_bound (t : Tree) : cut t ≤ bound t := by cases t <;> simp [cut,bound] <;> omega
theorem left_bound (t : Tree) : bound t.left ≤ bound t := by
  cases t <;> simp [Tree.left,bound] <;> omega
theorem right_bound (t : Tree) : bound t.right ≤ bound t := by
  cases t <;> simp [Tree.right,bound] <;> omega

theorem left_short (t : Tree) : t.left.height ≤ t.height := by
  cases t <;> simp [Tree.left,Tree.height] <;> omega
theorem right_short (t : Tree) : t.right.height ≤ t.height := by
  cases t <;> simp [Tree.right,Tree.height] <;> omega

theorem pick_bound (t : Tree) (k : Nat) : (t.pick k).getD 0 ≤ bound t := by
  induction t with
  | void => exact Nat.le_refl _
  | tip => exact Nat.le_refl _
  | node c l r a b =>
    rw [Tree.pick,bound]
    split <;> omega

end Tree

namespace Ctx
open Planar.QMinimum (Tree)
variable {I : Type u} {J : Type v} {G : Ctx I} {H : Ctx J} {f : J → I}
    {l r t : I → Tree} {c i : I → Nat} {p : I → Bool}

structure Tr (G : Ctx I) (t : I → Tree) : Prop where
  rep : G.Fast (fun v => Tree.store (t v))
  depth : G.Small (fun v => (t v).height)
  bound : G.Count (fun v => Tree.bound (t v))

theorem Tr.pull (x : G.Tr t) (k : Access G H f) : H.Tr (fun j => t (f j)) :=
  ⟨x.rep.pull k,x.depth.pull k,x.bound.pull k⟩
theorem Tr.ext (x : G.Tr t) (y : I → Cell) : (G.extend y).Tr t :=
  ⟨x.rep.ext y,x.depth,x.bound⟩
theorem Tr.node (a : G.Idx c) (x : G.Tr l) (y : G.Tr r) :
    G.Tr (fun v => .node (c v) (l v) (r v)) :=
  ⟨a.1.pair (x.rep.pair y.rep),
   ((x.depth.add y.depth).add (Small.const _ 1)).le (by intro i;rw [Tree.height];omega),
    a.2.max (x.bound.max y.bound)⟩

theorem Tr.void (G : Ctx I) : G.Tr (fun _ => .void) :=
  ⟨G.null,Small.const _ 0,Count.const _ 0⟩
theorem Tr.tip (a : G.Idx i) : G.Tr (fun v => .tip (i v)) :=
  ⟨a.1,Small.const _ 0,a.2⟩

theorem Tr.left (x : G.Tr t) : G.Tr (fun v => (t v).left) :=
  ⟨x.rep.right.left.same (fun _ => Tree.store_left _),
    x.depth.le (fun _ => Tree.left_short _),x.bound.mono (fun _ => Tree.left_bound _)⟩
theorem Tr.right (x : G.Tr t) : G.Tr (fun v => (t v).right) :=
  ⟨x.rep.right.right.same (fun _ => Tree.store_right _),
    x.depth.le (fun _ => Tree.right_short _),x.bound.mono (fun _ => Tree.right_bound _)⟩

theorem Tr.split (x : G.Tr t) : G.Test (fun w => Tree.split (t w)) :=
  x.rep.pairp.same (by intro v;cases t v <;> rfl)
theorem Tr.cut (x : G.Tr t) : G.Idx (fun w => Tree.cut (t w)) :=
  ⟨(cond x.split x.rep.left (Idx.const _ 0).1).same
    (by intro v;dsimp only;cases t v <;> rfl),
    x.bound.mono (fun _ => Tree.cut_bound _)⟩

theorem Tr.choose (q : G.Test p) (x : G.Tr l) (y : G.Tr r) :
    G.Tr (fun w => if p w then l w else r w) :=
  ⟨(cond q x.rep y.rep).same (by intro i;split <;>rfl),
    (x.depth.add y.depth).le (by intro i;split <;>omega),
    (x.bound.add y.bound).mono (by intro i;split <;>omega)⟩

end Ctx
end Planar.SCPU
