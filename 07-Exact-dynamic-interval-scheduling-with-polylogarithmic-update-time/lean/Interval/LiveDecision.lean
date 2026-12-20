module

public import Interval.LiveWitness

@[expose] public section

namespace Interval.Live
open Direct
open Retention
variable {τ : Domain}

inductive Action (τ : Domain) where
  | clear
  | paint (v : Value τ)
  | keep
deriving Inhabited

inductive Choice (τ : Domain) where
  | use (action : Action τ)
  | cut (k : Point τ)

abbrev DecideAt (τ : Domain) := Point τ → Point τ → Choice τ

def Permit (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (F M : Nat → Option Out) (a b : Nat) : Action τ → Prop
  | .clear => ∀ x, a ≤ x → x ≤ b → 2 ≤ (scan p x).count → Clean p f x
  | .paint v => Safe X (some v) ∧
      ∀ x, a ≤ x → x ≤ b → Good p f (imageOf p A) x (some (v.val X))
  | .keep => ∀ x, a ≤ x → x ≤ b →
      F x = explicitMap p x ∧ Good p f (imageOf p A) x (M x)

def StepOK (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (F M : Nat → Option Out) (why : Nat → Prop) (a b : Nat) : Choice τ → Prop
  | .use c => Permit X p f A F M a b c
  | .cut k => Split X a b why k

def Correct (X : Times τ) (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (F M : Nat → Option Out) (why : Nat → Prop) (test : DecideAt τ) :=
  ∀ a b, a.Ok X → b.Ok X → a.val X ≤ b.val X → b.val X ≤ B →
    StepOK X p f A F M why (a.val X) (b.val X) (test a b)

def joinTest (u v : Face τ) : DecideAt τ := fun a b =>
  let i := u.read a
  let j := u.read b
  let il := u.seek
  if i.count ≠ j.count then .cut (il j.count .bot)
  else
    let s := (v.read i.last).add i.count
    let t := (v.read j.last).add j.count
    let both := lift il v.seek i.count
    if s.count ≠ t.count then .cut (both t.count .bot)
    else if s.count < 2 then .use .clear
    else
      match probe u v a b with
      | none => .use .clear
      | some k =>
        if s.last = t.last then .use (.paint s)
        else .cut (cross both s k)

variable {X : Times τ} {B C : Nat} {l r : Pool} {f : Fresh}
  {A L R : List Nat} {u v : Face τ} {F M : Nat → Option Out}

theorem Pair.correct (j : Pair X B C l r f L R u v) (sub : L ++ R ⊆ A) :
    Correct X B (l ++ r) f A F M
      (Compact.freshCuts (scan l) (scan (l ++ r)) (imageOf (l ++ r) A)) (joinTest u v) := by
  intro a b oa ob ab bb
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  have sl := j.left.seek (i := a.val X) bb
  have sr := j.right.seek (i := (scan l (a.val X)).last) zc
  have i := j.left.read oa (Nat.le_trans ab bb)
  have k := j.left.read ob bb
  have s := j.through oa (Nat.le_trans ab bb)
  have t := j.through ob bb
  simp only [joinTest, s.count, t.count]
  split
  next diff =>
    rw [StepOK, k.count]
    rw [i.count, k.count] at diff
    obtain ⟨ok, ax, xb, jump⟩ := sl.jump j.rl ab bb diff
    exact ⟨ok, ax, xb, .inl jump⟩
  next same =>
    rw [i.count, k.count] at same
    have lc := Decidable.of_not_not same
    have both := first_lift ab bb j.rl lc sl sr
    split
    next diff =>
      rw [StepOK, i.count]
      obtain ⟨ok, ax, xb, jump⟩ := both.jump j.rp ab bb diff
      exact ⟨ok, ax, xb, .inr (.inl jump)⟩
    next h =>
      have pc := Decidable.of_not_not h
      split
      next low =>
        intro x ax xb high
        have := (j.rp.between ab bb pc ax xb).1
        omega
      rename_i high
      have rc : (scan r (scan l (a.val X)).last).count =
          (scan r (scan l (b.val X)).last).count := by
        simp only [scan_append, Out.add] at pc
        omega
      have info := j.evidence sub oa ob ab bb lc rc
      cases m : probe u v a b <;>
        rw [m, Direct.Evidence] at info
      case none => exact fun x ax xb _ => info x ax xb
      case some y =>
        obtain ⟨real, pos, km, ka, kb⟩ := info
        simp only [Point.eq_iff s.ok t.ok, s.last, t.last]
        split
        next eq =>
          refine ⟨⟨by rw [s.count]; omega,s.real (by rw [s.count]; omega)⟩,?_⟩
          intro x ax xb
          obtain ⟨cc, lo, hi⟩ := j.rp.between ab bb pc ax xb
          refine ⟨s.eq.trans (Out.ext cc.symm (by omega)),?_,?_⟩
          · rw [s.eq]; omega
          · rw [s.eq, show (scan (l ++ r) (a.val X)).last = y.val X by omega]
            exact km
        next ne =>
          have inv : First X (scan (l ++ r)) (a.val X) (b.val X)
              (lift u.seek v.seek (u.read a).count) := by
            rw [i.count]; exact both
          obtain ⟨ok, ax, xb, ac⟩ := inv.across j.rp ab bb pc s.eq s.ok real ⟨by omega, ka, kb⟩
          refine ⟨ok, ax, xb, .inr (.inr ⟨?_,_,km,ac⟩)⟩
          have hh := j.rp.between ab bb pc
            (show a.val X ≤ (cross (lift u.seek v.seek (u.read a).count)
              ((v.read (u.read a).last).add (u.read a).count) y).val X - 1 by omega) (by omega)
          omega

end Interval.Live
