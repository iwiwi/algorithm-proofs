module

public import Interval.LiveDelete

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Tick
variable {τ : Domain}

structure FastFace (w : Params) (u : Face τ) : Prop where
  first : Cheap w u.table.full u.starts
  mask : Tick.Bounded w u.table.mask
  last : u.ends.depth ≤ Direct.height w.w

def Face.ticks (u : Face τ) := getCost u.table.full u.starts

def Face.askCost (u : Face τ) (a b : Point τ) (i : Value τ) : Nat :=
  if i.count = 0 then 1
  else if i.count = 1 then 1 + (u.ends.find i.last).2
  else 1 + Tick.extract a b u.table.mask

def probeCost (u v : Face τ) (a b : Point τ) : Nat :=
  let i := u.read a
  let j := u.read b
  1 + u.ticks a + u.ticks b + u.askCost a b i +
    match u.ask a b i j with
    | some y => v.ticks y
    | none => v.ticks i.last + v.ticks j.last + v.askCost i.last j.last (v.read i.last)

def bothCost (u v : Face τ) (c k : Nat) (z : Point τ) : Nat :=
  1 + searchCost v.table.full v.starts (k-c) z +
    searchCost u.table.full u.starts c (v.seek (k-c) z)

def joinCost (u v : Face τ) : Price τ := fun a b =>
  let i := u.read a
  let j := u.read b
  1 + u.ticks a + u.ticks b +
    if i.count ≠ j.count then searchCost u.table.full u.starts j.count .bot
    else
      let s := (v.read i.last).add i.count
      let t := (v.read j.last).add j.count
      1 + v.ticks i.last + v.ticks j.last +
        if s.count ≠ t.count then bothCost u v i.count t.count .bot
        else if s.count < 2 then 0
        else
          1 + probeCost u v a b +
            match Live.probe u v a b with
            | none => 0
            | some k =>
              if s.last = t.last then 0
              else bothCost u v i.count s.count (crossPoint s k)

def updateCost (old : Rope τ) (y : Point τ) (fresh : Price τ) : Price τ := fun a b =>
  let u := old.read a
  let v := old.read b
  1 + Tick.get a old + Tick.get b old +
    if u.count < 2 then 0
    else if v.count < 2 then seek 1 .bot old
    else if u.count ≠ v.count then seek v.count .bot old
    else if ¬y.lt u.last = true ∧ ¬v.last.lt y = true then
      if u.last = v.last then fresh a b
      else seek u.count (crossPoint u y) old
    else 0


variable {u v : Face τ} {w : Params} {old : Rope τ}

theorem FastFace.point (h : FastFace w u) (x : Point τ) :
    u.ticks x ≤ 20*line w := h.first.inspections x

theorem FastFace.ask (h : FastFace w u) (a b : Point τ) (i : Value τ) :
    u.askCost a b i ≤ 25*line w := by
  have := h.mask.range a b
  have := Locator.find_time u.ends i.last
  have := h.last
  unfold Face.askCost
  unfold line Direct.height at *
  split
  · omega
  split <;> omega

theorem probe_le (left : FastFace w u) (right : FastFace w v) (a b : Point τ) :
    probeCost u v a b ≤ 131*line w := by
  have := left.point a
  have := left.point b
  have := left.ask a b (u.read a)
  have := right.point (u.read a).last
  have := right.point (u.read b).last
  have := right.ask (u.read a).last (u.read b).last (v.read (u.read a).last)
  have pos : 1 ≤ line w := Nat.succ_pos _
  simp only [probeCost]
  split
  next y _ => have := right.point y; omega
  · exact Nat.le_trans (Nat.add_le_add (by omega : 1 + u.ticks a + u.ticks b +
        u.askCost a b (u.read a) ≤ 66*line w)
      (Nat.add_le_add (Nat.add_le_add (right.point _) (right.point _)) (right.ask _ _ _)))
      (by omega)

theorem both_le (left : FastFace w u) (right : FastFace w v)
    (c k : Nat) (z : Point τ) : bothCost u v c k z ≤ 1 + 40*line w := by
  have := right.first.inverse (k-c) z
  have := left.first.inverse c (v.seek (k-c) z)
  unfold bothCost
  omega

theorem join_le (left : FastFace w u)
    (right : FastFace w v) (a b : Point τ) :
    joinCost u v a b ≤ 260 * line w := by
  let i := u.read a
  let j := u.read b
  let s := (v.read i.last).add i.count
  let t := (v.read j.last).add j.count
  have pos : 1 ≤ line w := Nat.succ_pos _
  have read1 := left.point a
  have read2 := left.point b
  have read3 := right.point i.last
  have read4 := right.point j.last
  have jump1 := left.first.inverse j.count .bot
  have jump2 := both_le left right i.count t.count .bot
  have sample := probe_le left right a b
  simp only [joinCost]
  unfold t at jump2
  dsimp only [i,j] at read3 read4 jump1 jump2
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  next k _ =>
    have extra := both_le left right i.count s.count (crossPoint s k)
    unfold s i at extra
    split <;> omega

theorem update_le (prior : Tick.Bounded w old)
    (left : FastFace w u)
    (right : FastFace w v) (y a b : Point τ) :
    updateCost old y (joinCost u v) a b ≤ 300*line w := by
  have := prior.inverse 1 .bot
  have := prior.point a
  have := prior.point b
  have := prior.inverse (old.read b).count .bot
  have := prior.inverse (old.read a).count (crossPoint (old.read a) y)
  have := join_le left right a b
  have pos : 1 ≤ line w := Nat.succ_pos _
  simp only [updateCost]
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · split <;> omega
  omega

end Interval.Live
