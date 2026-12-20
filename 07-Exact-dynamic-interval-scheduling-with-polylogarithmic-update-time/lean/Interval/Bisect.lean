module

public import Interval.Page
public import Interval.Cuts

@[expose] public section

/-!
One bisection visit performs the stop/split test, and either reuses a
subtree, replaces it by a constant, or combines the two recursive results.
Cost counts all visits including leaves.
-/
namespace Interval

inductive Action where
  | keep
  | paint (val : Entry)
  | divide
deriving Repr

abbrev Test := Nat → Nat → Action

structure Repair where
  page : Page
  visits : Nat
deriving Repr

def bisect (test : Test) : Nat → Nat → Nat → Page → Repair
  | 0, a, b, t =>
    match test a b with
    | .keep | .divide => ⟨t, 1⟩
    | .paint val => ⟨.flat val, 1⟩
  | d+1, a, b, t =>
    match test a b with
    | .keep => ⟨t, 1⟩
    | .paint val => ⟨.flat val, 1⟩
    | .divide =>
      let m := Page.mid a b
      let l := bisect test d a m t.lo
      let r := bisect test d (m+1) b t.hi
      ⟨Page.glue l.page r.page, 1 + l.visits + r.visits⟩

abbrev PointRule := Nat → Entry → Prop

def Justified (old : Nat → Entry) (rule : PointRule) (charge : Nat → Prop)
    (a b : Nat) : Action → Prop
  | .keep => ∀ x, a ≤ x → x ≤ b → rule x (old x)
  | .paint e => ∀ x, a ≤ x → x ≤ b → rule x e
  | .divide => ∃ x, a ≤ x ∧ x < b ∧ charge x

def Certified (B : Nat) (old : Nat → Entry) (rule : PointRule)
    (charge : Nat → Prop) (test : Test) : Prop :=
  ∀ a b, a ≤ b → b ≤ B → Justified old rule charge a b (test a b)

structure SoundRepair (rule : PointRule) (a b bill : Nat) (z : Repair) : Prop where
  ok : z.page.well a b
  holds : ∀ x, a ≤ x → x ≤ b → rule x (z.page.get a b x)
  paid : z.visits ≤ bill

open Score

theorem sum_charge {p : Nat → Prop} {a m b : Nat} (am : a ≤ m) (mb : m < b) :
    tally p a m + tally p (m+1) b ≤ tally p a b := by
  have h := Score.split p (show a ≤ m+1 by omega) (show m+1 ≤ b from mb)
  rw [Score.step p am] at h
  omega

theorem split_bill {p : Nat → Prop} {a m b d lc rc : Nat} (am : a ≤ m) (mb : m < b)
    (pos : 0 < tally p a b)
    (hl : lc ≤ 1 + 2 * (d * tally p a m))
    (hr : rc ≤ 1 + 2 * (d * tally p (m+1) b)) :
    1 + lc + rc ≤ 1 + 2 * ((d+1) * tally p a b) := by
  have h := Nat.mul_le_mul_left d (sum_charge (p := p) am mb)
  rw [Nat.mul_add] at h
  rw [Nat.succ_mul d]
  omega

theorem Certified.local_sound {B d a b : Nat} {old : Nat → Entry} {r : PointRule}
    {p : Nat → Prop} {test : Test} (cert : Certified B old r p test) {t : Page}
    (ab : a ≤ b) (bb : b ≤ B) (h : b < a + 2^d) (wt : t.well a b)
    (orig : ∀ x, a ≤ x → x ≤ b → t.get a b x = old x) :
    SoundRepair r a b (1 + 2 * (d * tally p a b)) (bisect test d a b t) := by
  induction d generalizing a b t with
  | zero =>
    have j := cert a b ab bb
    rw [bisect]
    cases htest : test a b <;> rw [htest, Justified] at j
    case keep =>
      refine ⟨wt, ?_, by simp⟩
      intro x ax xb
      have := j x ax xb
      rw [← orig x ax xb] at this
      exact this
    case paint e => exact ⟨by exact True.intro, j, by simp⟩
    case divide =>
      obtain ⟨x, ax, xb, _⟩ := j
      simp at h
      omega
  | succ d ih =>
    have j := cert a b ab bb
    rw [bisect]
    cases htest : test a b <;> rw [htest, Justified] at j
    case keep =>
      refine ⟨wt, ?_, Nat.le_add_right _ _⟩
      intro x ax xb
      have := j x ax xb
      rw [← orig x ax xb] at this
      exact this
    case paint e => exact ⟨by exact True.intro, j, Nat.le_add_right _ _⟩
    case divide =>
      obtain ⟨x, ax, xb, cx⟩ := j
      have ne : a < b := by omega
      obtain ⟨am, mb⟩ := Page.halves ne
      obtain ⟨hl, hr⟩ := Page.half_size h
      have il := ih am (by omega) hl wt.lo (fun y ay ym =>
        (Page.get_lo t ym).symm.trans (orig y ay (by omega)))
      have ir := ih (show Page.mid a b + 1 ≤ b from mb) bb hr wt.hi (fun y my yb =>
        (Page.get_hi t my).symm.trans (orig y (by omega) yb))
      refine ⟨Page.well.glue ne il.ok ir.ok, ?_,
        split_bill am mb (Score.positive ax xb cx) il.paid ir.paid⟩
      intro y ay yb
      simp only [Page.glue_get]
      split
      next ym => exact il.holds y ay ym
      next => exact ir.holds y (by omega) yb

theorem Certified.sound {B d : Nat} {r : PointRule} {p : Nat → Prop} {test : Test}
    {t : Page} (cert : Certified B (t.get 0 B) r p test) (h : B < 2^d) (wt : t.well 0 B) :
    SoundRepair r 0 B (1 + 2 * (d * tally p 0 B)) (bisect test d 0 B t) :=
  cert.local_sound (Nat.zero_le _) (Nat.le_refl _) (by omega) wt (fun _ _ _ => rfl)

end Interval
