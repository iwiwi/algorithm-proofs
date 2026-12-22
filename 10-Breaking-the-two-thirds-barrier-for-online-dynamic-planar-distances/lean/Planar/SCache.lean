module
public import Planar.SChange

@[expose] public section

namespace Planar.SCPU
open Cell
open Planar.QMinimum (Tree Score Cache)
universe u
abbrev Pos := Option QMinimum.Cell

namespace Memo
def pos : Pos → Cell
  | none => nil
  | some (i,j) => pair (nat i) (nat j)
def width : Pos → Nat
  | none => 0
  | some (i,j) => max i j
def store : Cache → Cell
  | .clear => nil
  | .one i x => pair (pos x) (nat i)
  | .fork x l r => pair (pos x) (pair (store l) (store r))
def bound : Cache → Nat
  | .clear => 0
  | .one i x => max (width x) i
  | .fork x l r => max (width x) (max (bound l) (bound r))

theorem compare_bound (d : Score) (x y : Pos) :
    width (QMinimum.compareCells d x y) ≤ max (width x) (width y) := by
  cases x <;> cases y <;> rw [QMinimum.compareCells] <;> try split
  all_goals first | exact Nat.le_max_left .. | exact Nat.le_max_right .. | simp

theorem top_bound (x : Cache) : width x.top ≤ bound x := by
  cases x <;> simp only [Cache.top,bound,width] <;> omega

theorem glue_bound (d : Score) (x y : Cache) :
    bound (Cache.glue d x y) ≤ max (bound x) (bound y) := by
  have := compare_bound d x.top y.top
  have := top_bound x;have := top_bound y
  rw [Cache.glue,bound];omega

theorem paint_bound (t : Tree) (z : Option Nat) :
    bound (Cache.paint t z) ≤ max (Tree.bound t) (z.getD 0) := by
  cases z with
  | none => exact Nat.zero_le _
  | some i =>
    have h := Tree.pick_bound t i
    cases w : t.pick i <;>
      simp only [Cache.paint,w,Option.map,bound,width,Option.getD] at * <;> omega

theorem push_bound (t : Tree) (x : Cache) :
    max (bound (Cache.push t x).1) (bound (Cache.push t x).2) ≤ max (Tree.bound t) (bound x) := by
  cases x with
  | clear => exact Nat.zero_le _
  | one i z =>
    have := paint_bound t.left (some i)
    have := paint_bound t.right (some i)
    have := Tree.left_bound t;have := Tree.right_bound t
    simp only [Cache.push,Option.getD,bound] at *;omega
  | fork => rw [Cache.push,bound];simp only;omega

theorem patch_bound (d : Score) (l r : Nat) (z : Option Nat) (h a b : Nat)
    (t s : Tree) (x : Cache) :
    bound (Cache.patch d l r z h a b t s x) ≤
      max (max (bound x) (z.getD 0)) (max (Tree.bound t) (Tree.bound s)) := by
  induction h generalizing a b t s x with
  | zero =>
    have := paint_bound s z
    rw [Cache.patch];split <;> omega
  | succ h ih =>
    have := paint_bound s z
    rw [Cache.patch];split
    · omega
    split
    · omega
    dsimp only
    have i := ih a ((a+b)/2) t.left s.left (Cache.push t x).1
    have j := ih ((a+b)/2) b t.right s.right (Cache.push t x).2
    have := push_bound t x
    have := Tree.left_bound t;have := Tree.left_bound s
    have := Tree.right_bound t;have := Tree.right_bound s
    refine Nat.le_trans (glue_bound d _ _) ?_
    omega

def row (x : Pos) := (x.getD (0,0)).1
def col (x : Pos) := (x.getD (0,0)).2
theorem row_le (x : Pos) : row x ≤ width x := by
  cases x <;> simp [row,width] <;> omega
theorem col_le (x : Pos) : col x ≤ width x := by
  cases x <;> simp [col,width] <;> omega

def stamp (x : Cache) := match x with
  | .one i _ => some i
  | _ => none
def lo (x : Cache) := match x with
  | .fork _ l _ => l
  | _ => Cache.clear
def hi (x : Cache) := match x with
  | .fork _ _ r => r
  | _ => Cache.clear

theorem push_eq (t : Tree) (x : Cache) :
    Cache.push t x =
      if (stamp x).isSome then
        (Cache.paint t.left (stamp x), Cache.paint t.right (stamp x))
      else (lo x, hi x) := by cases x <;> rfl

end Memo

namespace Ctx
variable {I J : Type u} {G : Ctx I} {H : Ctx J} {f : J → I}
    {t : I → Tree} {d : I → Score} {x y : I → Pos}
    {a b : I → Cache} {p : I → Bool} {i : I → Nat} {z : I → Option Nat}

structure PairId (G : Ctx I) (x : I → Pos) : Prop where
  rep : G.Fast (fun i => Memo.pos (x i))
  bound : G.Count (fun i => Memo.width (x i))

structure Box (G : Ctx I) (x : I → Cache) : Prop where
  rep : G.Fast (fun i => Memo.store (x i))
  bound : G.Count (fun i => Memo.bound (x i))

theorem PairId.pull (u : G.PairId x) (q : Access G H f) : H.PairId (fun j => x (f j)) :=
  ⟨u.rep.pull q,u.bound.pull q⟩
theorem Box.pull (u : G.Box a) (q : Access G H f) : H.Box (fun j => a (f j)) :=
  ⟨u.rep.pull q,u.bound.pull q⟩
theorem PairId.present (u : G.PairId x) : G.Test (fun w => (x w).isSome) :=
  u.rep.pairp.same (by intro w;cases x w <;> rfl)
theorem PairId.row (u : G.PairId x) : G.Idx (fun w => Memo.row (x w)) :=
  ⟨(cond u.present u.rep.left (Idx.const _ 0).1).same
    (by intro w;dsimp only;cases x w <;> rfl),u.bound.mono (fun _ => Memo.row_le _)⟩
theorem PairId.col (u : G.PairId x) : G.Idx (fun w => Memo.col (x w)) :=
  ⟨(cond u.present u.rep.right (Idx.const _ 0).1).same
    (by intro w;dsimp only;cases x w <;> rfl),u.bound.mono (fun _ => Memo.col_le _)⟩

theorem PairId.compare (g : G.Grid d) (u : G.PairId x) (v : G.PairId y) :
    G.PairId (fun i => QMinimum.compareCells (d i) (x i) (y i)) := by
  have q := (g (Access.refl G) u.row u.col).le (g (Access.refl G) v.row v.col)
  have c := u.present.and (v.present.neg.or q)
  refine ⟨(cond c u.rep v.rep).same ?_,(u.bound.max v.bound).mono (fun _ => Memo.compare_bound ..)⟩
  intro w
  cases s : x w <;> cases j : y w <;> simp [Memo.row,Memo.col,QMinimum.compareCells,QMinimum.value,id]
  rename_i a b
  by_cases hh : d w a.1 a.2 ≤ d w b.1 b.2 <;> simp [hh]

theorem Box.top (u : G.Box a) : G.PairId (fun i => (a i).top) :=
  ⟨u.rep.left.same (by intro w;cases a w <;> rfl),
   u.bound.mono (fun _ => Memo.top_bound _)⟩

theorem Box.clear (G : Ctx I) : G.Box (fun _ => .clear) :=
  ⟨G.null,Count.const _ 0⟩
theorem Box.glue (g : G.Grid d) (u : G.Box a) (v : G.Box b) :
    G.Box (fun i => Cache.glue (d i) (a i) (b i)) :=
  ⟨(PairId.compare g u.top v.top).rep.pair (u.rep.pair v.rep),
    (u.bound.max v.bound).mono (fun _ => Memo.glue_bound ..)⟩

theorem Box.paint (t₁ : G.Tr t) (v : G.Opt z) :
    G.Box (fun w => Cache.paint (t w) (z w)) := by
  have q := t₁.pick v.num
  have y := cond q.present (v.rep.pair q.rep) G.null
  refine ⟨(cond v.present (y.pair v.rep) G.null).same ?_,
    (t₁.bound.max v.bound).mono (fun _ => Memo.paint_bound ..)⟩
  intro i

  cases e : z i with
  | none => rfl
  | some j =>
    simp only [Option.getD,Cache.paint]
    cases (t i).pick j <;> rfl

theorem Box.choose (q : G.Test p) (u : G.Box a) (v : G.Box b) :
    G.Box (fun w => if p w then a w else b w) :=
  ⟨(cond q u.rep v.rep).same (by intro i;split <;> rfl),
    (u.bound.max v.bound).mono (by intro i;split <;>omega)⟩

theorem Box.stamp (u : G.Box a) : G.Opt (fun w => Memo.stamp (a w)) :=
  ⟨(cond u.rep.right.pairp G.null u.rep.right).same (by intro w;cases a w <;> rfl),
   u.bound.mono (by intro w;cases a w <;> simp [Memo.stamp,Memo.bound] <;> omega)⟩
theorem Box.lo (u : G.Box a) : G.Box (fun w => Memo.lo (a w)) :=
  ⟨u.rep.right.left.same (by intro w;cases a w <;> rfl),
   u.bound.mono (by intro w;cases a w <;> simp [Memo.lo,Memo.bound] <;> omega)⟩
theorem Box.hi (u : G.Box a) : G.Box (fun w => Memo.hi (a w)) :=
  ⟨u.rep.right.right.same (by intro w;cases a w <;> rfl),
   u.bound.mono (by intro w;cases a w <;> simp [Memo.hi,Memo.bound] <;> omega)⟩
theorem Box.same (u : G.Box a) (e : ∀ i, a i = b i) : G.Box b := funext e ▸ u

theorem Box.push (t₁ : G.Tr t) (u : G.Box a) :
    G.Box (fun w => (Cache.push (t w) (a w)).1) ∧ G.Box (fun w => (Cache.push (t w) (a w)).2) := by
  have v := u.stamp
  have y := Box.choose v.present (Box.paint t₁.left v) u.lo
  have z := Box.choose v.present (Box.paint t₁.right v) u.hi
  constructor
  · apply Box.same y
    intro w;rw [Memo.push_eq];split <;> rfl
  · apply Box.same z
    intro w;rw [Memo.push_eq];split <;> rfl

end Ctx
end Planar.SCPU
