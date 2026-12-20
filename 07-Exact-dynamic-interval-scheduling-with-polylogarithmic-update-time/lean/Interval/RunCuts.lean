module

public import Interval.RunInverse

@[expose] public section

namespace Interval.Direct
open Fast

variable {τ : Domain} {X : Times τ} {f : Transition} {a b B : Nat}
  {s : Search τ}

def lift (left right : Search τ) (c : Nat) : Search τ :=
  fun k z => left c (right (k-c) z)

theorem first_lift {l r : Pool} {il ir : Search τ} (ab : a ≤ b) (bb : b ≤ B)
    (rl : Regular (scan l) B) (lc : (scan l a).count = (scan l b).count)
    (sl : First X (scan l) a b il)
    (sr : First X (scan r) (scan l a).last (scan l b).last ir) :
    First X (scan (l ++ r)) a b (lift il ir (scan l a).count) := by
  intro k z safe before after
  have cap : (scan l a).count ≤ k := by
    simp only [Beyond, scan_append, Out.add] at after
    omega
  have same (x : Nat) (ax : a ≤ x) (xb : x ≤ b) :
      Beyond k (z.val X) (scan (l ++ r) x) ↔
      Beyond (k-(scan l a).count) (z.val X) (scan r (scan l x).last) := by
    have e := (rl.between ab bb lc ax xb).1
    simp only [Beyond, scan_append, Out.add]
    omega
  rw [same a (Nat.le_refl _) ab] at before
  rw [same b ab (Nat.le_refl _)] at after
  obtain ⟨ok, right⟩ := sr _ _ safe before after
  have leftEq (x : Nat) (ax : a ≤ x) (xb : x ≤ b) :
      Beyond (scan l a).count ((ir (k-(scan l a).count) z).val X) (scan l x) ↔
      Beyond (k-(scan l a).count) (z.val X) (scan r (scan l x).last) := by
    obtain ⟨e, lo, hi⟩ := rl.between ab bb lc ax xb
    rw [← right _ lo hi]
    unfold Beyond
    omega
  obtain ⟨valid, left⟩ := sl _ _ ok (fun h => before ((leftEq a (Nat.le_refl _) ab).mp h))
    ((leftEq b ab (Nat.le_refl _)).mpr after)
  exact ⟨valid, fun x ax xb => (left x ax xb).trans
    ((leftEq x ax xb).trans (same x ax xb).symm)⟩

def Split (X : Times τ) (a b : Nat) (why : Nat → Prop) (k : Point τ) :=
  k.Low X ∧ a < k.val X ∧ k.val X ≤ b ∧ why (k.val X - 1)

theorem First.edge {z : Point τ} {k : Nat} (inv : First X f a b s) (ab : a ≤ b)
    (ok : z.Low X) (no : ¬Beyond k (z.val X) (f a)) (yes : Beyond k (z.val X) (f b)) :
    Split X a b (fun i => ¬Beyond k (z.val X) (f i) ∧ Beyond k (z.val X) (f (i+1))) (s k z) := by
  obtain ⟨good, find⟩ := inv _ _ ok no yes
  have low : ¬(s k z).val X ≤ a := fun h => no ((find a (Nat.le_refl _) ab).mp h)
  have high := (find b ab (Nat.le_refl _)).mpr yes
  exact ⟨good, by omega, high, fun h => by
    have := (find _ (by omega) (by omega)).mpr h
    omega, (find _ (by omega) (by omega)).mp (by omega)⟩

theorem First.jump (inv : First X f a b s) (reg : Regular f B)
    (ab : a ≤ b) (bb : b ≤ B) (diff : (f a).count ≠ (f b).count) :
    Split X a b (Jump f) (s (f b).count .bot) := by
  have := reg.count ab bb
  obtain ⟨ok, ax, xb, no, yes⟩ := inv.edge (k := (f b).count) (z := .bot) ab True.intro
    (by unfold Beyond; omega) (by unfold Beyond; rw [Point.val]; omega)
  refine ⟨ok, ax, xb, ?_⟩
  simp only [Beyond, show (Point.bot (τ := τ)).val X = 0 from rfl] at no yes
  unfold Jump
  omega

def cross (s : Search τ) (v : Value τ) (y : Point τ) : Point τ :=
  s v.count (if v.last.lt y then y else y.next)

theorem First.across {v : Value τ} {y : Point τ} (inv : First X f a b s)
    (reg : Regular f B) (ab : a ≤ b) (bb : b ≤ B)
    (eq : (f a).count = (f b).count)
    (read : v.val X = f a) (ok : v.last.Ok X) (real : y.Real X)
    (span : (f a).last < (f b).last ∧ (f a).last ≤ y.val X ∧ y.val X ≤ (f b).last) :
    Split X a b (Across f (y.val X)) (cross s v y) := by
  let t := if v.last.lt y then y else y.next
  have vc : v.count = (f a).count := congrArg Out.count read
  have vl : v.last.val X = (f a).last := congrArg Out.last read
  have th : t.Low X ∧ (f a).last < t.val X ∧ t.val X ≤ (f b).last ∧
      y.val X ≤ t.val X ∧ t.val X ≤ y.val X + 1 := by
    simp only [t, Point.lt_iff ok real.low.ok]
    split
    · exact ⟨real.low, by omega⟩
    · exact ⟨real.next_low.1, by have := real.next_low.2; omega⟩
  obtain ⟨valid, ax, xb, no, yes⟩ := inv.edge (k := v.count) ab th.1
    (by unfold Beyond; omega) (by unfold Beyond; omega)
  let x := (s v.count t).val X - 1
  have cl := (reg.between ab bb eq (show a ≤ x by unfold x; omega)
    (show x ≤ b by unfold x; omega)).1
  have cr := (reg.between ab bb eq (show a ≤ x+1 by omega) (show x+1 ≤ b by unfold x; omega)).1
  refine ⟨valid, ax, xb, ?_⟩
  change Across f (y.val X) x
  unfold Across
  dsimp only [x] at cl cr ⊢
  unfold Beyond at no yes
  omega

end Interval.Direct
