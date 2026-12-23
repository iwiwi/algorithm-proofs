module
public import Two.Frontier.Group

@[expose] public section
namespace Two.Station
open Keys Duo Lamp

variable {H h i j n l r m a c u R : Nat} {s : Station} {b : Bool} {P : Int}

structure Elastic (H n : Nat) (s : Station) : Prop where
  small : s.level.weight ≤ n
  prev : s.older.shadow.size ≤ amp H 8 0 n+21
  pair : s.left.sent.size+s.right.sent.size ≤ 2*n

theorem roadBound (P : Int) (s : Station) :
    (s.road P).mass ≤ s.left.sent.size+s.right.sent.size+s.level.weight+s.older.shadow.size :=
  wire_le ..

theorem Elastic.road (h : Elastic H n s) (p : Large H) (P : Int) :
    (s.road P).mass ≤ amp H 9 0 n+21 := by
  have g := roadBound P s
  have := p.minAmp 8 0 n
  have := p.boost 8 0 n
  cases h
  simp only [Nat.reduceAdd] at *
  omega

theorem Account.otherBound (h : Elastic H n s) (p : Large H)
    {E : Nat} (d : Account P b s R E a c u) (r : R ≤ n) (k : c ≤ n)
    (empty : n=0 → s.other.size=0) :
    s.other.size ≤ amp H 10 0 n := by
  by_cases e : n=0
  · rw [empty e]; exact Nat.zero_le _
  have := d.other
  have := h.road p P
  have := p.minAmp 9 0 n
  have := p.boost 9 0 n
  simp only [Nat.reduceAdd] at *
  omega

structure PriceLimit (P : Int) (H n : Nat) (s : Station) : Prop where
  data : s.level.weight ≤ n
  keys : s.other.size ≤ amp H 11 0 n
  sent : s.site.sent.size ≤ s.other.size
  active : s.active.size ≤ n+1
  raw : s.raw.total ≤ amp H 6 0 n+20
  tags : s.marks.total ≤ amp H 7 0 n+25
  first : (s.link P).mass ≤ n
  sign : (s.tags P).mass ≤ amp H 5 0 n+20
  endp : (s.road P).mass ≤ amp H 9 0 n+21

theorem PriceLimit.rate (v : PriceLimit P H n s) (p : Large H) (b : Bool) :
    s.reserve P b ≤ amp H 12 0 n+1000 := by
  have := p.minAmp 11 0 n
  have := p.raise (show 5 ≤ 11 by decide) (show 0 ≤ 0 by decide) n
  have := p.raise (show 6 ≤ 11 by decide) (show 0 ≤ 0 by decide) n
  have := p.raise (show 9 ≤ 11 by decide) (show 0 ≤ 0 by decide) n
  have := p.raise (show 7 ≤ 11 by decide) (show 0 ≤ 0 by decide) n
  have := p.boost 11 0 n
  have := anchorBound P s
  have := crossingBound P s
  have k : s.samples P b ≤ 12*s.level.weight+s.other.size := Window.pot_le ..
  cases v
  unfold reserve pen size
  simp only [Nat.reduceAdd] at *
  omega

end Two.Station
