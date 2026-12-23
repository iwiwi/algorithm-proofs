module
public import Two.Frontier.OrdinaryRate

@[expose] public section
namespace Two
open Duo Keys Change

namespace Duo.Marks

structure Modest (H h n : Nat) (x : Marks) : Prop where
  front : x.fronts.size ≤ n+1
  high : x.high.size ≤ h*amp H 3 0 n+1
  mid : x.middle.size ≤ h*amp H 3 0 n+1

variable {H h n i j : Nat} {s l r : Marks}

theorem Modest.raise (w : Modest H h i s) (t : i ≤ j) :
    Modest H h j s := by
  have v := Nat.mul_le_mul_left h (amp_mono H 3 0 t)
  cases w
  constructor <;> omega

theorem Tiny.modest (h : s.Tiny) (H d n : Nat) : Modest H d n s :=
  ⟨Nat.le_trans h.1 (Nat.le_add_left ..),Nat.le_trans h.2.1 (Nat.le_add_left ..),
    Nat.le_trans h.2.2 (Nat.le_add_left ..)⟩

theorem Modest.amount (p : Large H) (len : h ≤ H) (k : Modest H h n s) :
    s.total ≤ amp H 5 1 n+3 := by
  have := amp_hm len 3 0 n
  have := p.minAmp 4 1 n
  have := p.boost 4 1 n
  cases k
  unfold total
  simp only [Nat.reduceAdd] at *
  omega

theorem Modest.placardFees {P : Int} {a b : Duo} {v : Int → Int}
    (_g : h ≤ H) (x : Modest H h i l) (y : Modest H h j r) (e : i+j ≤ n) :
    let m := placards P a b v l r
    m.base.mass ≤ n+2 ∧
    m.mid.mass ≤ h*amp H 3 0 n+11*n+14 ∧
    m.endpts.mass ≤ h*amp H 3 0 n+n+4 := by
  have := placards_limits P a b v l r
  have := amp_dist H h 3 0 e
  cases x; cases y
  omega

end Duo.Marks

namespace Station

variable {P : Int} {b : Bool} {H h n i j a c u R : Nat} {s : Station}

structure Upper (P : Int) (s : Station) (H h n : Nat) : Prop where
  base : (s.tags P).base.mass ≤ n+2
  middle : (s.tags P).mid.mass ≤ h*amp H 3 0 n+11*n+14
  last : (s.tags P).endpts.mass ≤ h*amp H 3 0 n+n+4

theorem upper (P : Int) (g : h ≤ H) (x : s.left.signs.Modest H h i)
    (y : s.right.signs.Modest H h j) (e : i+j ≤ n) : Upper P s H h n := by
  have m := x.placardFees (P:=P) (a:=s.left.duo) (b:=s.right.duo) (v:=s.right.val) g y e
  exact ⟨m.1,m.2.1,m.2.2⟩

theorem Upper.sum (p : Large H) (len : h ≤ H) (k : Upper P s H h n) :
    (s.tags P).mass ≤ amp H 5 1 n+20 := by
  have := amp_hm len 3 0 n
  have := p.minAmp 4 1 n
  have := p.boost 4 1 n
  cases k
  unfold Shipment.mass
  simp only [Nat.reduceAdd] at *
  omega

theorem Account.signs (p : Large H) (g : Upper P s H h n)
    (v : s.Ready P b) (t : R ≤ n) (r : c ≤ n) (front : s.marks.fronts.size ≤ n+1)
    (hot : s.site.mature → 1 ≤ n) {E : Nat} (m : Account P b s R E a c u) :
    s.marks.Modest H (h+1) n := by
  cases e : s.site.mature with
  | false => exact Marks.Tiny.modest (v.own.cold e).2.2 _ _ _
  | true =>
    have := hot e
    have := p.minAmp 2 0 n
    have := p.boost 2 0 n
    have := amp_inc H h 3 0 n
    cases g; cases m
    simp only [Nat.reduceAdd] at *
    constructor <;> omega

end Station
end Two
