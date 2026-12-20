module

public import Interval.RunCompose

@[expose] public section

namespace Interval.Direct
open Rope

variable {τ : Domain}

def updateTest (old : Table τ) (y : Point τ) (fresh : Test τ) : Test τ := fun a b =>
  let u := old.full.read a
  let v := old.full.read b
  if u.count ≠ v.count then .cut (old.full.search v.count .bot)
  else if ¬y.lt u.last = true ∧ ¬v.last.lt y = true then
    if u.last = v.last then fresh a b
    else .cut (cross old.full.search u y)
  else .use old

variable {X : Times τ} {B C : Nat} {p q l r : Pool} {f : Fresh}
  {G A L R : List Nat} {u v old : Table τ} {y : Point τ} {left : Transition}

theorem update_correct {fresh : Test τ}
    (real : y.Real X) (prior : DataOK X B p f G old)
    (ch : Change B p q (imageOf p G) (imageOf q A) (y.val X))
    (cert : Correct X B q f A (Causes left (scan q) (imageOf q A)) fresh) :
    Correct X B q f A (Issues (scan p) left (scan q) (imageOf p G) (imageOf q A) (y.val X))
      (updateTest old y fresh) := by
  intro a b oa ob ab bb
  have inv := prior.index.first (i := a.val X) ch.prior bb
  have i := prior.index.look oa (Nat.le_trans ab bb)
  have j := prior.index.look ob bb
  simp only [updateTest, i.count, j.count, Point.lt_iff real.low.ok i.ok,
    Point.lt_iff j.ok real.low.ok, Point.eq_iff i.ok j.ok, i.last, j.last, Nat.not_lt]
  split
  next ne =>
    obtain ⟨ok, ax, xb, jump⟩ := inv.jump ch.prior ab bb ne
    exact ⟨ok, ax, xb, .inl jump⟩
  next eq' =>
    have eq := Decidable.of_not_not eq'
    split
    next inside =>
      split
      next same =>
        have body := cert a b oa ob ab bb
        cases ca : fresh a b <;> rw [ca, Justified] at body
        case use => exact body
        case cut x =>
          obtain ⟨ok, ax, xb, why⟩ := body
          refine ⟨ok, ax, xb, .inr (.inr ?_)⟩
          rcases why with jl | jn | gain
          · exact .inl jl
          · exact .inr (.inl jn)
          refine .inr (.inr ⟨gain, ?_⟩)
          rintro ⟨k, _, ac⟩
          have c1 := ch.prior.between ab bb eq
            (show a.val X ≤ x.val X - 1 by omega) (by omega)
          have c2 := ch.prior.between ab bb eq
            (show a.val X ≤ x.val X - 1 + 1 by omega) (by omega)
          have := ac.2.1
          omega
      next diff =>
        obtain ⟨ok, ax, xb, ac⟩ := inv.across ch.prior ab bb eq i.eq i.ok real ⟨by omega, inside⟩
        exact ⟨ok, ax, xb, .inr (.inl ac)⟩
    next outside =>
      obtain ⟨⟨M, mask, labels⟩, F, full, values⟩ := prior
      refine ⟨⟨M, mask, ?_⟩, F, full, ?_⟩
      · intro x ax xb
        have mid := ch.prior.between ab bb eq ax xb
        have bound := Nat.le_trans xb bb
        have pair := ch.steady x bound (by omega)
        have rule := labels x (Nat.zero_le _) bound
        cases e : M x <;> rw [e, Label] at rule
        case none =>
          simp only [Label, Clean, ← pair.2]
          exact rule
        case some z => exact ⟨rule.1.trans pair.1, rule.2.1, ch.persist rule.2.2⟩
      · intro x ax xb
        have mid := ch.prior.between ab bb eq ax xb
        have bound := Nat.le_trans xb bb
        exact (values x (Nat.zero_le _) bound).trans (ch.steady x bound (by omega)).1

end Interval.Direct
