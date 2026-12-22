module

public import Interval.Inverse

@[expose] public section

/-!
A directed repair consumes an actual charged adjacency. Its recursive calls
use disjoint sets of remaining adjacencies. Subcalls all read the same
snapshot. A persistent splice joins their answers.
-/
namespace Interval.Fast

open Score

structure Sheets where
  mask : Grid
  full : Grid
deriving Inhabited, Repr

def blank : Sheets := ⟨.flat none, .flat none⟩

def Sheets.valid (u : Sheets) (d B : Nat) : Prop :=
  u.mask.shape d 0 B ∧ u.full.shape d 0 B

theorem blank_valid (d B : Nat) : blank.valid d B :=
  ⟨Grid.flat_shape .., Grid.flat_shape ..⟩

abbrev Cell := Entry × Out

def Sheets.cell (u : Sheets) (d B x : Nat) : Cell :=
  ⟨u.mask.look d 0 B x, u.full.readAt d B x⟩

def Sheets.mix (u v : Sheets) (d B l r : Nat) : Sheets :=
  ⟨u.mask.splice v.mask d 0 B l r, u.full.splice v.full d 0 B l r⟩

def painted (base : Grid) (e : Entry) : Sheets :=
  ⟨.flat e, if e.isSome then .flat e else base⟩

variable {d B a b x : Nat} {u v : Sheets} {base : Grid}

theorem mix_valid (l r : Nat) (old : u.valid d B) (src : v.valid d B) :
    (u.mix v d B l r).valid d B :=
  ⟨Grid.shape_splice l r old.1 src.1, Grid.shape_splice l r old.2 src.2⟩

theorem mix_cell (u v : Sheets) (l r : Nat) (w : B < 2^d) (xb : x ≤ B) :
    (u.mix v d B l r).cell d B x =
    if l ≤ x ∧ x ≤ r then v.cell d B x else u.cell d B x := by
  have size : B < 0 + 2^d := by simpa using w
  simp only [Sheets.mix, Sheets.cell, Grid.readAt, Grid.look_splice _ _ l r
    (Nat.zero_le _) xb size]
  split <;> rfl

theorem painted_valid (e : Entry) (ok : base.shape d 0 B) : (painted base e).valid d B := by
  cases e
  · exact ⟨Grid.flat_shape .., ok⟩
  · exact ⟨Grid.flat_shape .., Grid.flat_shape ..⟩

theorem painted_cell (e : Entry) (base : Grid) (d B x : Nat) :
    (painted base e).cell d B x = (e, e.getD (base.readAt d B x)) := by
  cases e <;> simp [Sheets.cell, painted, Grid.readAt, Grid.look_flat]

inductive Direction where
  | keep
  | paint (e : Entry)
  | cut (x : Nat)
deriving Repr

abbrev DecideRange := Nat → Nat → Direction

abbrev Rule := Nat → Cell → Prop

def Reasons (old : Nat → Cell) (prev : Transition) (goal : Rule) (issue : Nat → Prop)
    (a b : Nat) : Direction → Prop
  | .keep => ∀ x, a ≤ x → x ≤ b → goal x (old x)
  | .paint e => ∀ x, a ≤ x → x ≤ b → goal x (e, e.getD (prev x))
  | .cut y => a ≤ y ∧ y < b ∧ issue y

def Correct (B : Nat) (old : Nat → Cell) (prev : Transition) (goal : Rule)
    (issue : Nat → Prop) (test : DecideRange) : Prop :=
  ∀ a b, a ≤ b → b ≤ B → Reasons old prev goal issue a b (test a b)

structure Fixup where
  sheets : Sheets
  visits : Nat
deriving Inhabited, Repr

def repair (test : DecideRange) (d B : Nat) (u : Sheets) (base : Grid) :
    Nat → Nat → Nat → Fixup
  | 0, _, _ => ⟨u, 1⟩
  | n+1, a, b =>
    match test a b with
    | .keep => ⟨u, 1⟩
    | .paint e => ⟨u.mix (painted base e) d B a b, 1⟩
    | .cut y =>
      let l := repair test d B u base n a y
      let r := repair test d B u base n (y+1) b
      ⟨l.sheets.mix r.sheets d B (y+1) b, 1 + l.visits + r.visits⟩

def fix (test : DecideRange) (d B : Nat) (u : Sheets) (base : Grid) : Fixup :=
  repair test d B u base (B+1) 0 B

structure Repaired (d B : Nat) (goal : Rule) (issue : Nat → Prop) (a b : Nat)
    (r : Fixup) : Prop where
  good : r.sheets.valid d B
  holds : ∀ x, a ≤ x → x ≤ b → goal x (r.sheets.cell d B x)
  cost : r.visits ≤ 1 + 2*tally issue a b

theorem use_cut {issue : Nat → Prop} (ax : a ≤ x) (xb : x < b) (hit : issue x) :
    tally issue a b = tally issue a x + 1 + tally issue (x+1) b := by
  rw [Score.split issue (show a ≤ x+1 by omega) (show x+1 ≤ b from xb),
    Score.step issue ax, ite_eq_left hit]

variable {goal : Rule} {issue : Nat → Prop} {test : DecideRange}

theorem Correct.repair_ok (ok : Correct B (u.cell d B) (base.readAt d B) goal issue test)
    (w : B < 2^d) (old : u.valid d B) (src : base.shape d 0 B)
    {n : Nat} (ab : a ≤ b) (bb : b ≤ B) (room : b < a+n) :
    Repaired d B goal issue a b (repair test d B u base n a b) := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    have h := ok a b ab bb
    rw [repair]
    cases e : test a b <;> rw [e, Reasons] at h
    case keep => exact ⟨old, h, Nat.le_add_right ..⟩
    case paint mark =>
      refine ⟨mix_valid _ _ old (painted_valid _ src), ?_, Nat.le_add_right ..⟩
      intro x ax xb
      dsimp only
      rw [mix_cell _ _ a b w (Nat.le_trans xb bb), ite_eq_left ⟨ax, xb⟩, painted_cell]
      exact h x ax xb
    case cut y =>
      obtain ⟨ay, yb, reason⟩ := h
      have left := ih ay (Nat.le_trans (Nat.le_of_lt yb) bb) (by omega)
      have right := ih (show y+1 ≤ b from yb) bb (by omega)
      refine ⟨mix_valid _ _ left.good right.good, ?_, ?_⟩
      · intro x ax xb
        dsimp only
        rw [mix_cell _ _ (y+1) b w (Nat.le_trans xb bb)]
        split
        next ins => exact right.holds x ins.1 xb
        next out => exact left.holds x ax (by omega)
      · rw [use_cut ay yb reason]
        dsimp only
        have := left.cost
        have := right.cost
        omega

theorem Correct.sound (ok : Correct B (u.cell d B) (base.readAt d B) goal issue test)
    (w : B < 2^d) (old : u.valid d B) (src : base.shape d 0 B) :
    Repaired d B goal issue 0 B (fix test d B u base) :=
  ok.repair_ok w old src (Nat.zero_le _) (Nat.le_refl _) (by omega)

end Interval.Fast
