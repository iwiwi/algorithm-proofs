module

public import Interval.LiveDecision

@[expose] public section

namespace Interval.Live
open Direct
open Retention
variable {τ : Domain}


def updateTest (old : Rope τ) (y : Point τ) (fresh : DecideAt τ) : DecideAt τ := fun a b =>
  let u := old.read a
  let v := old.read b
  if u.count < 2 then .use .clear
  else if v.count < 2 then .cut (old.search 1 .bot)
  else if u.count ≠ v.count then .cut (old.search v.count .bot)
  else if ¬y.lt u.last = true ∧ ¬v.last.lt y = true then
    if u.last = v.last then fresh a b
    else .cut (cross old.search u y)
  else .use .keep

variable {X : Times τ} {B : Nat} {p q : Pool} {f : Fresh}
  {G A : List Nat} {old : Rope τ} {y : Point τ} {left : Transition}
  {M : Nat → Option Out}

theorem Full.low_iff (prior : Full X B p old) {x : Point τ}
    (ok : x.Ok X) (xb : x.val X ≤ B) :
    (old.read x).count < 2 ↔ (scan p (x.val X)).count < 2 := by
  rw [(prior.raw.look ok xb).count,shadow_eq]
  split <;> simp_all

theorem update_correct {fresh : DecideAt τ}
    (real : y.Real X) (prior : Full X B p old) (mark : ValidMask B p f G M)
    (ord : Sorted p) (sub : q ⊆ p)
    (ch : Change B p q (imageOf p G) (imageOf q A) (y.val X))
    (cert : Correct X B q f A (explicitMap p) M
      (Compact.freshCuts left (scan q) (imageOf q A)) fresh) :
    Correct X B q f A (explicitMap p) M
      (Compact.deleteCuts (scan p) left (scan q) (imageOf p G) (imageOf q A) (y.val X))
      (updateTest old y fresh) := by
  intro a b oa ob ab bb
  have i := prior.raw.look oa (Nat.le_trans ab bb)
  have j := prior.raw.look ob bb
  simp only [updateTest, prior.low_iff oa (Nat.le_trans ab bb), prior.low_iff ob bb]
  split
  next low =>
    intro x ax xb hi
    have := (ch.prior.count ax (Nat.le_trans xb bb)).1
    have := count_le sub ord x
    omega
  rename_i high
  split
  next low =>
    obtain ⟨ok,tag⟩ := prior.tag ch.prior bb low
    have le := (tag _ bb).mpr low
    have gt := mt (tag _ (Nat.le_trans ab bb)).mp high
    refine ⟨ok,by omega,le,.inl ?_⟩
    have h₁ := mt (tag ((old.search 1 .bot).val X - 1) (by omega)).mpr (by omega)
    have h₂ := (tag ((old.search 1 .bot).val X - 1 + 1) (by omega)).mp (by omega)
    unfold Jump
    omega
  rename_i high'
  rw [shadow_eq,ite_eq_right high] at i
  rw [shadow_eq,ite_eq_right high'] at j
  have inv := prior.old_first (a := a.val X) ch.prior bb (Nat.not_lt.mp high')
  simp only [i.count, j.count, Point.lt_iff real.low.ok i.ok,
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
        cases ca : fresh a b <;> rw [ca, StepOK] at body
        case use => exact body
        case cut x =>
          obtain ⟨ok, ax, xb, why⟩ := body
          refine ⟨ok, ax, xb, .inr (.inr ?_)⟩
          rcases why with jl | jn | gain
          · exact .inl jl
          · exact .inr (.inl jn)
          refine .inr (.inr ⟨gain, ?_⟩)
          rintro ⟨_, k, _, ac⟩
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
      intro x ax xb
      have mid := ch.prior.between ab bb eq ax xb
      have bound := Nat.le_trans xb bb
      have pair := ch.steady x bound (by omega)
      refine ⟨congrArg packed pair.1,?_⟩
      have rule := mark x bound
      cases e : M x <;> rw [e,Good] at rule
      case none =>
        simp only [Good,Clean,← pair.2,← pair.1]
        exact rule
      case some z => exact ⟨rule.1.trans pair.1, rule.2.1, ch.persist rule.2.2⟩

end Interval.Live
