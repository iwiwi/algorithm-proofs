module

public import Coord.Variable

/-! # Same-polarity contacts that settle both outputs -/
@[expose] public section

namespace Coordinated
open SplineCore SplinePotential Cells Cells.Local Simple

inductive Duo where
  | AA | AC | AK | WA | WW | WK
  deriving DecidableEq, Repr

namespace Duo

def first : Duo → Role
  | .AA | .AC | .AK => .A
  | _ => .W

def second : Duo → Role
  | .AA | .WA => .A
  | .WW => .W
  | .AC => .simple .C
  | _ => .simple .K

structure Row where
  a : Rat
  b : Rat
  l : Rat
  m : Rat

def row : Duo → Row
  | .AA => ⟨47584/100000,17573/100000,41634/100000,41634/100000⟩
  | .AC => ⟨430/1000,141/1000,639/1000,318/1000⟩
  | .AK => ⟨80/1000,1/1000,368/1000,272/1000⟩
  | .WA => ⟨96/1000,95/1000,284/1000,236/1000⟩
  | .WW => ⟨93/1000,0,185/1000,185/1000⟩
  | .WK => ⟨190/1000,0,702/1000,0⟩

theorem row_ok (i : Duo) :
    0 ≤ i.row.b ∧ i.row.b ≤ i.row.a ∧ i.row.b ≤ i.row.l ∧ i.row.b ≤ i.row.m ∧
    i.row.a ≤ 1 ∧ i.row.l ≤ 1 ∧ i.row.m ≤ 1 := by cases i <;> decide +kernel

def small (i : Duo) (p q r : Rat) :=
  r+i.row.b*(1-p-q+r)+i.row.l*(p-r)+i.row.m*(q-r)

def large (i : Duo) (p q r : Rat) := 1-(1-i.row.a)*(1-p-q+r)

def right (i : Duo) (p q r : Rat) :=
  if i = .WA then i.small p q r + (1-i.row.m)*(q-r)
  else i.large p q r - (1-i.row.l)*(p-r)

def booked (i : Duo) (p q r : Rat) :=
  (i.first.deg+1)*i.large p q r + (i.first.deg-1)*i.small p q r +
    (i.second.deg-i.first.deg)*i.right p q r

theorem paid (i : Duo) {p q r : Rat} (hp : unit p) (hq : unit q)
    (hpw : i.first = .W → s ≤ p) (hqw : i.second = .W → s ≤ q)
    (hc : i.second = .simple .C → q = s) (hk : i.second = .simple .K → q = 3/4)
    (hr : Joint p q r) :
    i.first.credit p + i.second.credit q ≤ i.booked p q r + h (i.small p q r) + h (i.large p q r) := by
  cases i with
  | AA =>
    have h0 := AA_valid p q r hp.1 hp.2 hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    simp only [Cells.Local.AA,Form.val] at h0
    simp only [first,second,Role.credit,Role.deg,booked,small,large,right,row,G]
    grind
  | AC =>
    have he := hc rfl; subst q
    have h0 := AC_valid p s r hp.1 hp.2 Rat.le_refl Rat.le_refl hr.1 hr.2.1 hr.2.2
    simp only [Cells.Local.AC,Form.val,zero_price] at h0
    simp only [first,second,Role.credit,Role.deg,booked,small,large,right,row,price,deg,G]
    unfold s at h0 ⊢
    grind
  | AK =>
    have he := hk rfl; subst q
    have h0 := AK_valid p (3/4) r hp.1 hp.2 Rat.le_refl Rat.le_refl hr.1 hr.2.1 hr.2.2
    simp only [Cells.Local.AK,Form.val,zero_price] at h0
    simp only [first,second,Role.credit,Role.deg,booked,small,large,right,row,price,deg,G]
    grind
  | WA =>
    have h0 := WA_valid p q r (hpw rfl) hp.2 hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    simp only [Cells.Local.WA,Form.val] at h0
    simp only [first,second,Role.credit,Role.deg,booked,small,large,right,row,Rat.max_def,show s ≤ p from hpw rfl,↓reduceIte,G,Q]
    grind
  | WW =>
    have h0 := WW_valid p q r (hpw rfl) hp.2 (hqw rfl) hq.2 hr.1 hr.2.1 hr.2.2
    simp only [Cells.Local.WW,Form.val] at h0
    simp only [first,second,Role.credit,Role.deg,booked,small,large,right,row,Rat.max_def,show s ≤ p from hpw rfl,show s ≤ q from hqw rfl,↓reduceIte,Q]
    grind
  | WK =>
    have he := hk rfl; subst q
    have h0 := WK_valid p (3/4) r (hpw rfl) hp.2 Rat.le_refl Rat.le_refl hr.1 hr.2.1 hr.2.2
    simp only [Cells.Local.WK,Form.val,zero_price] at h0
    simp only [first,second,Role.credit,Role.deg,booked,small,large,right,row,price,deg,Rat.max_def,show s ≤ p from hpw rfl,↓reduceIte,Q]
    grind
end Duo
end Coordinated
