module
public import Two.Frontier.FaultRate

@[expose] public section
namespace Two
open Duo Keys Change

namespace Duo.Book

/-- The first family transmits each leaf occurrence once. Faults,
unlike leaf occurrences, can enter at every height. -/
structure Ordinary (H h n f : Nat) (t : Book) : Prop where
  lo : t.base.size ≤ amp H 5 0 (n+h*f)
  med : t.mid.size ≤ h*amp H 7 0 (n+H*f)
  high : t.endpts.size ≤ h*amp H 9 1 (n+H*f)

variable {H h n i j f u v : Nat} {l r t : Book}

theorem Ordinary.sharp (p : Large H) (len : h ≤ H) (x : t.Ordinary H h n f) :
    t.weight ≤ amp H 10 2 (n+H*f) := by
  have a := Nat.le_trans x.lo (amp_mono H 5 0 (Nat.add_le_add_left
    (Nat.mul_le_mul_right f len) n))
  have b := Nat.le_trans x.med (Nat.mul_le_mul_right _ len)
  have c := Nat.le_trans x.high (Nat.mul_le_mul_right _ len)
  rw [←amp_more] at b c
  have := p.raise (show 5 ≤ 9 by decide) (show 0 ≤ 2 by decide) (n+H*f)
  have := p.raise (show 7 ≤ 9 by decide) (show 1 ≤ 2 by decide) (n+H*f)
  have := p.boost 9 2 (n+H*f)
  unfold weight
  simp only [Nat.reduceAdd] at *
  omega

/-- Only output changes of the first map and the obstruction to
switching the second fallback are relevant to activation. -/
def watched (x : Book) := x.base.union x.mid

theorem Ordinary.amount (p : Large H) (len : h ≤ H) (age : f ≤ n)
    (x : t.Ordinary H h n f) : t.weight ≤ amp H 11 3 n := by
  have a := x.sharp p len
  rw [amp_add,←amp_scale,←amp_more] at a
  have := p.raise (show 10 ≤ 10 by decide) (show 2 ≤ 3 by decide) n
  have := amp_mono H 10 3 age
  have := p.boost 10 3 n
  simp only [Nat.reduceAdd] at *
  omega

theorem Ordinary.shipBound {P : Int} {a b B : Duo}
    (p : Large H) (len : h ≤ H) (x : l.Ordinary H h i u) (y : r.Ordinary H h j v)
    (e : i+j ≤ n) (d : u+v ≤ f) :
    let m := ship P a b B l r
    m.base.mass + amp H 5 0 f ≤ amp H 5 0 (n+(h+1)*f) ∧
    m.mid.mass + amp H 5 0 f ≤ (h+1)*amp H 7 0 (n+H*f) ∧
    m.endpts.mass + amp H 5 2 f ≤ (h+1)*amp H 9 1 (n+H*f) := by
  have l := shipping_limits P a b B l r
  have split (s : Nat) : i+s*u+(j+s*v) ≤ n+s*f := by
    have g := Nat.mul_le_mul_left s d
    rw [Nat.mul_add] at g
    omega
  have a₀ := amp_sum H 5 0 (split h)
  have a₁ := amp_mono H 5 0 (Nat.add_le_add_left (Nat.mul_le_mul_right f len) n)
  have a₂ : f ≤ n+H*f := Nat.le_trans (Nat.le_mul_of_pos_left _ p.pos) (Nat.le_add_left ..)
  have a₃ := amp_mono H 5 0 a₂
  have a₄ := amp_mono H 5 1 (Nat.le_add_left (H*f) n)
  rw [←amp_scale,←amp_more] at a₄
  have := amp_dist H h 7 0 (split H)
  have := amp_dist H h 9 1 (split H)
  have b := Nat.mul_le_mul_right (amp H 7 0 (n+H*f)) len
  rw [←amp_more] at b
  have := p.boost 6 0 (n+H*f)
  have := p.boost 8 1 (n+H*f)
  have := p.raise (show 5 ≤ 6 by decide) (show 0 ≤ 0 by decide) (n+H*f)
  have := p.raise (show 6 ≤ 8 by decide) (show 0 ≤ 1 by decide) (n+H*f)
  have := p.raise (show 5 ≤ 8 by decide) (show 1 ≤ 1 by decide) (n+H*f)
  have := p.raise (show 7 ≤ 8 by decide) (show 1 ≤ 1 by decide) (n+H*f)
  cases x; cases y
  have := amp_inc H h 7 0 (n+H*f)
  have := amp_inc H h 9 1 (n+H*f)
  have z : n+(h+1)*f = n+h*f+f := by rw [Nat.succ_mul,Nat.add_assoc]
  rw [z,amp_add H 5 0 (n+h*f) f]
  simp only [Nat.reduceAdd] at *
  omega

theorem Ordinary.shipTotal {P : Int} {a b B : Duo}
    (p : Large H) (len : h+1 ≤ H) (x : l.Ordinary H h i u) (y : r.Ordinary H h j v)
    (e : i+j ≤ n) (d : u+v ≤ f) :
    (ship P a b B l r).mass ≤ amp H 10 2 (n+H*f) := by
  have := x.shipBound (P:=P) (a:=a) (b:=b) (B:=B) p (by omega) y e d
  have := amp_mono H 5 0 (Nat.add_le_add_left (Nat.mul_le_mul_right f len) n)
  have b := Nat.mul_le_mul_right (amp H 7 0 (n+H*f)) len
  have c := Nat.mul_le_mul_right (amp H 9 1 (n+H*f)) len
  rw [←amp_more] at b c
  have := p.raise (show 5 ≤ 9 by decide) (show 0 ≤ 2 by decide) (n+H*f)
  have := p.raise (show 7 ≤ 9 by decide) (show 1 ≤ 2 by decide) (n+H*f)
  have := p.boost 9 2 (n+H*f)
  unfold Shipment.mass
  simp only [Nat.reduceAdd] at *
  omega

end Duo.Book

namespace Station
variable {P : Int} {b : Bool} {H h n i j a c u f v w : Nat} {s : Station}

/-- Ordinary fields pay for actual edits. A carry without a local
edit does not change their loss bound. -/
structure Plain (P : Int) (H f : Nat) (s : Station) : Prop where
  base : s.level.base.size ≤ (s.link P).base.mass + amp H 5 0 f
  middle : s.level.mid.size ≤ (s.link P).mid.mass + amp H 5 0 f
  extra : s.level.endpts.size ≤ (s.link P).endpts.mass + amp H 5 2 f

theorem Account.plain (p : Large H) (d : Account P b s (amp H 5 1 f) (amp H 5 0 f) a c u) :
    Plain P H f s := ⟨d.base,d.middle,Nat.le_trans d.extra
      (Nat.add_le_add_left (p.raise (Nat.le_refl _) (by decide) _) _)⟩

theorem Account.none (d : Account P b s 0 0 a c u) (H : Nat) :
    Plain P H 0 s := ⟨d.base,d.middle,d.extra⟩

theorem Plain.ordinary (p : Large H) (len : h ≤ H)
    (x : s.left.book.Ordinary H h i v) (y : s.right.book.Ordinary H h j w)
    (e : i+j ≤ n) (m : v+w ≤ f) (d : Plain P H f s) :
    s.level.Ordinary H (h+1) n f := by
  have g := x.shipBound (P:=P) (a:=s.left.duo) (b:=s.right.duo) (B:=s.prior.duo)
    p len y e m
  exact ⟨Nat.le_trans d.base g.1, Nat.le_trans d.middle g.2.1, Nat.le_trans d.extra g.2.2⟩

end Station
end Two
