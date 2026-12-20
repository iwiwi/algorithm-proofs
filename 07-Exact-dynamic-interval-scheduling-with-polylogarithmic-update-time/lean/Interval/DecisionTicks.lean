module

public import Interval.VisitTicks

@[expose] public section

/-! These counters use the same decision branches and the same search
arguments as the page code. No scan of unused AVL subtrees is charged. -/
namespace Interval.Direct.Tick

variable {τ : Domain} {w : Params}

abbrev Price (τ : Domain) := Point τ → Point τ → Nat

def probe (u v : Table τ) (a b z y : Point τ) : Nat :=
  1 + extract a b u.mask +
    match Rope.extract a b u.mask with
    | some h => get h.last v.full
    | none => extract z y v.mask

def second (l r : Rope τ) (c k : Nat) (z : Point τ) : Nat :=
  1 + seek (k-c) z r + seek c (r.search (k-c) z) l

def crossPoint (v : Value τ) (y : Point τ) := if v.last.lt y then y else y.next

def joinTest (u v : Table τ) : Price τ := fun a b =>
  let i := u.full.read a
  let j := u.full.read b
  1 + get a u.full + get b u.full +
    if i.count ≠ j.count then seek j.count .bot u.full
    else
      let s := (v.full.read i.last).add i.count
      let t := (v.full.read j.last).add j.count
      1 + get i.last v.full + get j.last v.full +
        if s.count ≠ t.count then second u.full v.full i.count t.count .bot
        else
          1 + probe u v a b i.last j.last +
            match Direct.probe u v a b i.last j.last with
            | none => 0
            | some k =>
              if s.last = t.last then 0
              else second u.full v.full i.count s.count (crossPoint s k)

def updateTest (old : Table τ) (y : Point τ) (fresh : Price τ) : Price τ := fun a b =>
  let u := old.full.read a
  let v := old.full.read b
  1 + get a old.full + get b old.full +
    if u.count ≠ v.count then seek v.count .bot old.full
    else if ¬y.lt u.last = true ∧ ¬v.last.lt y = true then
      if u.last = v.last then fresh a b
      else seek u.count (crossPoint u y) old.full
    else 0

variable {l r : Rope τ} {u v old : Table τ}

theorem probe_le (left : Bounded w u.mask) (right : Bounded w v.mask)
    (full : Bounded w v.full) (a b z y : Point τ) : probe u v a b z y ≤ 1 + 48*line w := by
  have := left.range a b
  have := right.range z y
  unfold probe
  split
  next h _ => have := full.point h.last; omega
  · omega

theorem second_le (left : Bounded w l) (right : Bounded w r)
    (c k : Nat) (z : Point τ) : second l r c k z ≤ 1 + 24*line w := by
  have := right.inverse (k-c) z
  have := left.inverse c (r.search (k-c) z)
  unfold second
  omega

theorem join_le (left : Bounded w u.full ∧ Bounded w u.mask)
    (right : Bounded w v.full ∧ Bounded w v.mask) (a b : Point τ) :
    joinTest u v a b ≤ 128 * line w := by
  let i := u.full.read a
  let j := u.full.read b
  let s := (v.full.read i.last).add i.count
  let t := (v.full.read j.last).add j.count
  have pos : 1 ≤ line w := Nat.succ_pos _
  have read1 := left.1.point a
  have read2 := left.1.point b
  have read3 := right.1.point i.last
  have read4 := right.1.point j.last
  have jump1 := left.1.inverse j.count .bot
  have jump2 := second_le left.1 right.1 i.count t.count .bot
  have sample := probe_le left.2 right.2 right.1 a b i.last j.last
  simp only [joinTest]
  unfold t at jump2
  dsimp only [i,j] at read3 read4 jump1 jump2 sample
  split
  · omega
  split
  · omega
  split
  · omega
  next k _ =>
    have extra := second_le left.1 right.1 i.count s.count (crossPoint s k)
    unfold s i at extra
    split <;> omega

theorem update_le (prior : Bounded w old.full)
    (left : Bounded w u.full ∧ Bounded w u.mask)
    (right : Bounded w v.full ∧ Bounded w v.mask) (y a b : Point τ) :
    updateTest old y (joinTest u v) a b ≤ 160*line w := by
  have := prior.point a
  have := prior.point b
  have := prior.inverse (old.full.read b).count .bot
  have := prior.inverse (old.full.read a).count (crossPoint (old.full.read a) y)
  have := join_le left right a b
  have pos : 1 ≤ line w := Nat.succ_pos _
  simp only [updateTest]
  split
  · omega
  split
  · split <;> omega
  omega

end Interval.Direct.Tick
