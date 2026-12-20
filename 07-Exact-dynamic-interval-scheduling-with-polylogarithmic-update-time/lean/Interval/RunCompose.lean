module

public import Interval.RunWitness

@[expose] public section

namespace Interval.Direct

open Rope

variable {τ : Domain}

def joinTest (base : Rope τ) (u v : Table τ) : Test τ := fun a b =>
  let i := u.full.read a
  let j := u.full.read b
  let il := u.full.search
  if i.count ≠ j.count then .cut (il j.count .bot)
  else
    let s := (v.full.read i.last).add i.count
    let t := (v.full.read j.last).add j.count
    let both := lift il v.full.search i.count
    if s.count ≠ t.count then .cut (both t.count .bot)
    else
      match probe u v a b i.last j.last with
      | none => .use (inheritBase base)
      | some k =>
        if s.last = t.last then .use (paint s)
        else .cut (cross both s k)

variable {X : Times τ} {B C : Nat} {l r : Pool} {f : Fresh}
  {A L R : List Nat} {u v : Table τ} {base : Rope τ}

theorem Pair.correct (j : Pair X B C l r f L R u v) (sub : L ++ R ⊆ A)
    (src : Full X B (scan (baseOf f (l ++ r))) base) :
    Correct X B (l ++ r) f A
      (Causes (scan l) (scan (l ++ r)) (imageOf (l ++ r) A)) (joinTest base u v) := by
  intro a b oa ob ab bb
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  have sl := j.left.index.first (i := a.val X) j.rl bb
  have sr := j.right.index.first (i := (scan l (a.val X)).last) j.rr zc
  have i := j.left.index.look oa (Nat.le_trans ab bb)
  have k := j.left.index.look ob bb
  have s := j.through oa (Nat.le_trans ab bb)
  have t := j.through ob bb
  simp only [joinTest, s.count, t.count]
  split
  next diff =>
    rw [Justified, k.count]
    rw [i.count, k.count] at diff
    obtain ⟨ok, ax, xb, jump⟩ := sl.jump j.rl ab bb diff
    exact ⟨ok, ax, xb, .inl jump⟩
  next same =>
    rw [i.count, k.count] at same
    have lc := Decidable.of_not_not same
    have both := first_lift ab bb j.rl lc sl sr
    split
    next diff =>
      rw [Justified, i.count]
      obtain ⟨ok, ax, xb, jump⟩ := both.jump j.rp ab bb diff
      exact ⟨ok, ax, xb, .inr (.inl jump)⟩
    next h =>
      have pc := Decidable.of_not_not h
      have rc : (scan r (scan l (a.val X)).last).count =
          (scan r (scan l (b.val X)).last).count := by
        simp only [scan_append, Out.add] at pc
        omega
      have info := j.evidence sub oa ob ab bb lc rc
      cases m : probe u v a b (u.full.read a).last (u.full.read b).last <;>
        rw [m, Evidence] at info
      case none => exact inherit_ok src bb info
      case some y =>
        obtain ⟨real, pos, km, ka, kb⟩ := info
        simp only [Point.eq_iff s.ok t.ok, s.last, t.last]
        split
        next eq =>
          refine paint_ok ⟨?_,s.real ?_⟩ ?_ ?_
          · rw [s.count]; exact pos
          · rw [s.count]; exact pos
          · intro x ax xb
            obtain ⟨cc, lo, hi⟩ := j.rp.between ab bb pc ax xb
            exact s.eq.trans (Out.ext cc.symm (by omega))
          · rw [s.last, show (scan (l ++ r) (a.val X)).last = y.val X by omega]
            exact km
        next ne =>
          have inv : First X (scan (l ++ r)) (a.val X) (b.val X)
              (lift u.full.search v.full.search (u.full.read a).count) := by
            rw [i.count]; exact both
          obtain ⟨ok, ax, xb, ac⟩ := inv.across j.rp ab bb pc s.eq s.ok real ⟨by omega, ka, kb⟩
          exact ⟨ok, ax, xb, .inr (.inr ⟨_, km, ac⟩)⟩

end Interval.Direct
