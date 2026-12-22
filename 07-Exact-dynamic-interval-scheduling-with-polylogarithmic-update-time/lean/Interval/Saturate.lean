module

public import Interval.OneJob

@[expose] public section

namespace Interval.Retention

def combineHit (r : Pool) (u v : Option Nat) : Option Nat :=
  match u with
  | some y => some (scan r y).last
  | none => v

variable {l r p : Pool} {f : Fresh} {A D : List Nat} {a b B C x : Nat}

theorem combine_evidence (bc : B ≤ C) (le : Ends C l) (rd : ∀ z ∈ D, C ≤ z)
    (rl : Regular (scan l) B) (rr : Regular (scan r) C)
    (ab : a ≤ b) (bb : b ≤ B)
    (lc : (scan l a).count = (scan l b).count)
    (rc : (scan r (scan l a).last).count = (scan r (scan l b).last).count)
    {u v : Option Nat} (left : Witness l f A a b u)
    (right : Witness r f D (scan l a).last (scan l b).last v) :
    Fast.Evidence l r f A D a b (combineHit r u v) := by
  have zm := (rl.between ab bb lc ab (Nat.le_refl _)).2.1
  have zc := scan_last_le le (Nat.le_trans bb bc)
  cases u with
  | some y =>
    obtain ⟨pos, mem, lo, hi⟩ := left
    have bound := rr.between zm zc rc lo hi
    simp only [combineHit, Fast.Evidence, scan_append, Out.add]
    exact ⟨by omega, image_left mem r D, bound.2⟩
  | none =>
    cases v with
    | some z =>
      obtain ⟨pos, mem, lo, hi⟩ := right
      simp only [combineHit, Fast.Evidence, scan_append, Out.add]
      exact ⟨by omega, image_right mem A le rd, lo, hi⟩
    | none =>
      intro x ax xb
      have bound := rl.between ab bb lc ax xb
      exact (left x ax xb).join (right _ bound.2.1 bound.2.2)

/-- A logical masked cell. The low suffix always has no explicit record. -/
def Good (p : Pool) (f : Fresh) (ks : List Nat) (x : Nat) : Option Out → Prop
  | none => 2 ≤ (scan p x).count → Clean p f x
  | some z => z = scan p x ∧ 2 ≤ z.count ∧ z.last ∈ ks

def ValidMask (B : Nat) (p : Pool) (f : Fresh) (A : List Nat)
    (mask : Nat → Option Out) : Prop :=
  ∀ x, x ≤ B → Good p f (imageOf p A) x (mask x)

/-- Blank suffixes can be inherited when rebuilding a truncated page,
even when the real low outputs of the two prefixes differ. -/
theorem inherit_packed (ord : Sorted p) {m : Option Out}
    (hit : Good p f A x m) :
    m.or (packed (scan (baseOf f p) x)) = packed (scan p x) := by
  cases m with
  | some z =>
    obtain ⟨rfl, pos, _⟩ := hit
    rw [packed, packed, ite_eq_right (Nat.not_lt.mpr pos)]
    rfl
  | none =>
    by_cases high : 2 ≤ (scan p x).count
    · rw [(hit high).drop]
      rfl
    have sub : baseOf f p ⊆ p := List.filter_sublist.subset
    have := count_le sub ord x
    simp [packed, show (scan p x).count < 2 by omega,
      show (scan (baseOf f p) x).count < 2 by omega]

variable {mask : Nat → Option Out}

theorem high_hit (reg : Regular (scan p) B) (ok : ValidMask B p f A mask)
    (ab : a ≤ b) (bb : b ≤ B) (eq : (scan p a).count = (scan p b).count)
    {z : Out} (ax : a ≤ x) (xb : x ≤ b) (hit : mask x = some z) :
    Witness p f A a b (some z.last) := by
  have valid := ok x (Nat.le_trans xb bb)
  rw [hit, Good] at valid
  obtain ⟨rfl, pos, mem⟩ := valid
  have between := reg.between ab bb eq ax xb
  exact ⟨by omega, mem, between.2⟩

theorem high_miss (reg : Regular (scan p) B) (ok : ValidMask B p f A mask)
    (ab : a ≤ b) (bb : b ≤ B) (eq : (scan p a).count = (scan p b).count)
    (pos : 2 ≤ (scan p a).count) (miss : ∀ x, a ≤ x → x ≤ b → mask x = none) :
    Witness p f A a b none := by
  intro x ax xb
  have valid := ok x (Nat.le_trans xb bb)
  rw [miss x ax xb, Good] at valid
  exact valid (by rw [(reg.between ab bb eq ax xb).1]; exact pos)

/-- Saturate exactly the positive fibers with a hit. -/
def Covered (B : Nat) (p : Pool) (mask : Nat → Option Out) (x : Nat) :=
  ∃ y, y ≤ B ∧ scan p x = scan p y ∧ mask y ≠ none

open Classical in
noncomputable def saturate (B : Nat) (p : Pool) (mask : Nat → Option Out)
    (x : Nat) : Option Out :=
  if Covered B p mask x then some (scan p x) else none

theorem saturate_good (ok : ValidMask B p f A mask) :
    ValidMask B p f A (saturate B p mask) := by
  intro x xb
  rw [saturate]
  split
  next h =>
    obtain ⟨y, yb, same, got⟩ := h
    have t := ok y yb
    cases s : mask y with
    | none => contradiction
    | some z =>
      rw [s, Good] at t
      obtain ⟨rfl, pos, mem⟩ := t
      rw [Good, same]
      exact ⟨rfl, pos, mem⟩
  next miss =>
    have blank : mask x = none := Classical.byContradiction (fun h => miss ⟨x,xb,rfl,h⟩)
    exact blank ▸ ok x xb

theorem saturated {y : Nat} (same : scan p x = scan p y) :
    saturate B p mask x = saturate B p mask y := by
  unfold saturate Covered
  simp only [same]
  split <;> rfl

theorem fiber_interval (reg : Regular (scan p) B) (ab : a ≤ b) (bb : b ≤ B)
    (same : scan p a = scan p b) (ax : a ≤ x) (xb : x ≤ b) :
    scan p x = scan p a := by
  have t := reg.between ab bb (congrArg Out.count same) ax xb
  rw [← same] at t
  exact Out.ext t.1 (Nat.le_antisymm t.2.2 t.2.1)

end Interval.Retention
