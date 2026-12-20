module

public import Interval.GridMeasure

@[expose] public section

namespace Interval.Fast.Meter

def buildTicks (d a : Nat) : Nat → Pool → Atlas → Nat
  | _, [], _ => 1
  | 0, i :: _, _ => 2 + spanTicks d 0 (limit d a) 0 i.l
  | h+1, i :: is, s =>
    let xs := i :: is
    let m := a + 2^h
    let ls := low d m xs
    let rs := high d m xs
    let tl := build d a h ls s.left
    let tr := build d m h rs s.right
    4 + 6 * xs.length + buildTicks d a h ls s.left +
      buildTicks d m h rs s.right +
      fixTicks (makeTest d a h tl.patch tr.patch) d a h tl.patch

theorem build_le (d a h : Nat) (xs : Pool) (s : Atlas) :
    buildTicks d a h xs s ≤ 64*(d+1)*(build d a h xs s).work := by
  induction h generalizing a xs s with
  | zero =>
    cases xs with
    | nil => simp only [buildTicks, build, Nat.mul_one]; omega
    | cons i is =>
      have := span_le d 0 (limit d a) 0 i.l
      simp only [buildTicks, build, Nat.mul_one]
      omega
  | succ h ih =>
    cases xs with
    | nil => simp only [buildTicks, build, Nat.mul_one]; omega
    | cons i is =>
      let xs := i :: is
      let m := a + 2^h
      let ls := low d m xs
      let rs := high d m xs
      let L := (build d a h ls s.left).patch
      let R := (build d m h rs s.right).patch
      have subl := ih a ls s.left
      have subr := ih m rs s.right
      have page := fix_le (makeTest d a h L R) d a h L blank s.top
      have scan := Nat.mul_le_mul_right xs.length (show 6 ≤ 64*(d+1) by omega)
      simp only [buildTicks, build, Nat.mul_add (64*(d+1)), Nat.mul_one]
      simp only [L, R, ls, rs, xs, m] at subl subr page scan
      omega

def rejoinTicks (d a h : Nat) (old l r : Book) (y : Nat) : Nat :=
  let test := updateTest d (limit d a) old.top.full y (makeTest d a h l r)
  fixTicks test d a h l

def reviseTicks (d a : Nat) : Nat → Job → Book → Atlas → Nat
  | 0, _, _, _ => 1
  | h+1, j, z, u =>
    let m := a + 2^h
    if addr d j < m then
      let l := revise d a h j z.left u.left
      let y := (z.right.top.full.readAt d (limit d m) l.terminal).last
      6 + reviseTicks d a h j z.left u.left +
        lookTicks d 0 (limit d m) l.terminal +
        rejoinTicks d a h z l.patch z.right y
    else
      let r := revise d m h j z.right u.right
      6 + reviseTicks d m h j z.right u.right +
        rejoinTicks d a h z z.left r.patch r.terminal

theorem rejoin_le (d a h : Nat) (old l r : Book) (y : Nat) (s : Grid) :
    rejoinTicks d a h old l r y ≤ 64*(d+1) *
      (fix (updateTest d (limit d a) old.top.full y (makeTest d a h l r))
        d (limit d a) old.top s).visits :=
  fix_le _ _ _ _ _ _ _

theorem revise_le (d a h : Nat) (j : Job) (old : Book) (u : Atlas) :
    reviseTicks d a h j old u ≤ 64*(d+1)*(revise d a h j old u).work := by
  induction h generalizing a old u with
  | zero => simp only [reviseTicks, revise, Nat.mul_one]; omega
  | succ h ih =>
    let m := a + 2^h
    simp only [reviseTicks, revise]
    split
    next test =>
      let changed := revise d a h j old.left u.left
      let y := (old.right.top.full.readAt d (limit d m) changed.terminal).last
      have sub := ih a old.left u.left
      have merge := rejoin_le d a h old changed.patch old.right y u.top
      simp only [recombine, Nat.mul_add (64*(d+1)), Nat.mul_one, look_eq]
      simp only [y, m, changed] at merge
      omega
    next test =>
      let changed := revise d m h j old.right u.right
      have sub := ih m old.right u.right
      have merge := rejoin_le d a h old old.left changed.patch changed.terminal u.top
      simp only [recombine, Nat.mul_add (64*(d+1)), Nat.mul_one]
      simp only [changed, m] at merge sub
      omega

end Interval.Fast.Meter
