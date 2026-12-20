module

public import Interval.Directed

@[expose] public section

/-!
The actual instructions for joining two transitions. A right hit may be
unreachable from the left child. Its last value still lies between the
endpoint values and supplies a valid witness.
-/
namespace Interval.Fast

structure DataOK (d B : Nat) (p : Pool) (f : Fresh) (A : List Nat) (u : Sheets) : Prop where
  mask : Marks d B p f A u.mask
  full : u.full.FitsGrid d B (scan p)

def agree (p : Pool) (f : Fresh) (ks : List Nat) : Rule := fun x v =>
  Label p f ks x v.1 ∧ v.2 = scan p x

variable {d B C x a b : Nat} {p l r : Pool} {f : Fresh} {A D : List Nat}
  {u v : Sheets} {base : Grid} {issue : Nat → Prop}

theorem DataOK.valid (h : DataOK d B p f A u) : u.valid d B := ⟨h.mask.well, h.full.1⟩

theorem Repaired.done {s : Fixup} (h : Repaired d B (agree p f (imageOf p A))
    issue 0 B s) : DataOK d B p f A s.sheets :=
  ⟨⟨h.good.1, fun y yb => (h.holds y (Nat.zero_le _) yb).1⟩,
    h.good.2, fun y yb => (h.holds y (Nat.zero_le _) yb).2⟩

/-- Combine the certificates of both children. -/
structure Combine (d B C : Nat) (l r : Pool) (f : Fresh) (A D : List Nat)
    (u v : Sheets) : Prop where
  bc : B ≤ C
  wc : C < 2^d
  le : Ends C l
  rd : ∀ z ∈ D, C ≤ z
  rl : Regular (scan l) B
  rr : Regular (scan r) C
  rp : Regular (scan (l ++ r)) B
  left : DataOK d B l f A u
  right : DataOK d C r f D v

def probe (d B C : Nat) (u v : Sheets) (a b z w : Nat) : Option Nat :=
  match u.mask.extract d 0 B a b with
  | some y => some (v.full.readAt d C y.last).last
  | none => (v.mask.extract d 0 C z w).map Out.last

def Evidence (l r : Pool) (f : Fresh) (A D : List Nat) (a b : Nat) : Option Nat → Prop
  | none => ∀ x, a ≤ x → x ≤ b → Clean (l ++ r) f x
  | some k => 0 < (scan (l ++ r) a).count ∧ k ∈ imageOf (l ++ r) (A ++ D) ∧
    (scan (l ++ r) a).last ≤ k ∧ k ≤ (scan (l ++ r) b).last

theorem Combine.width (j : Combine d B C l r f A D u v) : B < 2^d :=
  Nat.lt_of_le_of_lt j.bc j.wc

theorem Combine.evidence (j : Combine d B C l r f A D u v) (ab : a ≤ b) (bb : b ≤ B)
    (lc : (scan l a).count = (scan l b).count)
    (rc : (scan r (scan l a).last).count = (scan r (scan l b).last).count) :
    Evidence l r f A D a b (probe d B C u v a b (scan l a).last (scan l b).last) := by
  have zm := (j.rl.between ab bb lc ab (Nat.le_refl _)).2.1
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  unfold probe
  cases h : u.mask.extract d 0 B a b with
  | some y =>
    obtain ⟨x, ax, xb, rfl, pos, mem⟩ := j.left.mask.found j.width h
    obtain ⟨cc, lo, hi⟩ := j.rl.between ab bb lc ax xb
    have bound := j.rr.between zm zc rc lo hi
    dsimp only
    rw [j.right.full.2 _ (Nat.le_trans hi zc), Evidence, scan_append, scan_append]
    exact ⟨by simp only [Out.add]; omega, image_left mem r D, bound.2⟩
  | none =>
    cases e : v.mask.extract d 0 C (scan l a).last (scan l b).last with
    | some y =>
      obtain ⟨z, lo, hi, rfl, pos, mem⟩ := j.right.mask.found j.wc e
      have bound := j.rr.between zm zc rc lo hi
      simp only [Option.map, Evidence, scan_append, Out.add]
      exact ⟨by omega, image_right mem A j.le j.rd, bound.2⟩
    | none =>
      intro x ax xb
      have bound := j.rl.between ab bb lc ax xb
      exact (j.left.mask.miss j.width h ax xb (Nat.le_trans xb bb)).join
        (j.right.mask.miss j.wc e bound.2.1 bound.2.2 (Nat.le_trans bound.2.2 zc))

/-- The second test can use a composed count, including the left count,
because equal left counts were checked first. -/
def joinTest (d B C : Nat) (u v : Sheets) : DecideRange := fun a b =>
  let i := u.full.readAt d B a
  let j := u.full.readAt d B b
  let il := u.full.first d B
  if i.count ≠ j.count then .cut (jumpAt il j)
  else
    let s := (v.full.readAt d C i.last).add i.count
    let t := (v.full.readAt d C j.last).add j.count
    let both := liftSearch il (v.full.first d C) i.count
    if s.count ≠ t.count then .cut (jumpAt both t)
    else
      match probe d B C u v a b i.last j.last with
      | none => .paint none
      | some k =>
        if s.last = t.last then .paint (some s)
        else .cut (crossAt both s k)

theorem Combine.correct (j : Combine d B C l r f A D u v)
    (src : base.FitsGrid d B (scan (baseOf f (l ++ r)))) (old : Nat → Cell) :
    Correct B old (base.readAt d B)
      (agree (l ++ r) f (imageOf (l ++ r) (A ++ D)))
      (Causes (scan l) (scan (l ++ r)) (imageOf (l ++ r) (A ++ D)))
      (joinTest d B C u v) := by
  intro a b ab bb
  have ac := scan_last_le j.le (Nat.le_trans ab (Nat.le_trans bb j.bc))
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  have sl := inverse_grid j.left.full j.width j.rl a bb
  have sr := inverse_grid j.right.full j.wc j.rr (scan l a).last zc
  simp only [joinTest, j.left.full.2 a (Nat.le_trans ab bb), j.left.full.2 b bb,
    j.right.full.2 _ ac, j.right.full.2 _ zc, ← scan_append]
  split
  next diff =>
    obtain ⟨ax, xb, jump⟩ := sl.jump j.rl ab bb diff
    exact ⟨ax, xb, .inl jump⟩
  next h =>
    have lc := Decidable.of_not_not h
    have both := inverse_lift ab bb j.rl lc sl sr
    split
    next diff =>
      obtain ⟨ax, xb, jump⟩ := both.jump j.rp ab bb diff
      exact ⟨ax, xb, .inr (.inl jump)⟩
    next h' =>
      have pc := Decidable.of_not_not h'
      have rc : (scan r (scan l a).last).count = (scan r (scan l b).last).count := by
        simp only [scan_append, Out.add] at pc
        omega
      have info := j.evidence ab bb lc rc
      cases m : probe d B C u v a b (scan l a).last (scan l b).last <;>
        rw [m, Evidence] at info
      case none =>
        intro x ax xb
        exact ⟨info x ax xb, (src.2 x (Nat.le_trans xb bb)).trans (info x ax xb).drop⟩
      case some k =>
        obtain ⟨pos, km, ka, kb⟩ := info
        dsimp only
        split
        next eq =>
          intro x ax xb
          obtain ⟨cc, lo, hi⟩ := j.rp.between ab bb pc ax xb
          have fixed : scan (l ++ r) a = scan (l ++ r) x :=
            Out.ext cc.symm (by omega)
          have hk : (scan (l ++ r) a).last = k := by omega
          exact ⟨⟨fixed, pos, hk.symm ▸ km⟩, fixed⟩
        next ne =>
          obtain ⟨ax, xb, ac⟩ := both.across j.rp ab bb pc
            (k := k) ⟨by omega, ka, kb⟩
          exact ⟨ax, xb, .inr (.inr ⟨k, km, ac⟩)⟩

end Interval.Fast
