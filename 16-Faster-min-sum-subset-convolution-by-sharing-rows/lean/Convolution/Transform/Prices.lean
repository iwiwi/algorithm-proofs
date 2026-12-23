module

public import Convolution.Transform.Plan

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Dimension arithmetic, table sizes and work budgets. -/

namespace MSSC.Shifts.Plan

def w (a : Plan) := 2*(2*length a.p)
def size (a : Plan) := height a.p * a.w

theorem area_bound : Within cap size bill := by
  apply ((Within.refl cap bill).times 4).mono
  intro a
  rw [size,w,← width_eq,area_eq]
  exact Nat.mul_le_mul_left _ (units_le _)

theorem poly : Poly cap p := (Poly.base _).mono depth
theorem lp : Poly cap (fun a => low a.p) := poly.mono fun _ => Nat.div_le_self ..
theorem dp : Poly cap (fun a => high a.p) := poly.mono fun _ => Nat.sub_le ..
theorem np : Poly cap (fun a => next a.p) := lp.add (.const 2)

theorem small : Small cap (fun a => limit a.cap a.p) :=
  Small.pow2 ((Poly.base _).add (((Poly.base _).mono fun _ => Nat.sub_le ..).mul (Poly.base _)))

theorem sf : ShortTable cap f := ShortTable.ofBound small left
theorem sg : ShortTable cap g := ShortTable.ofBound small right
theorem sx : ShortTable cap x := spectrum_short dp _ _ sf
theorem sy : ShortTable cap y := spectrum_short dp _ _ sg

theorem pos (a : Plan) : 0<a.w :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))

theorem eq (a : Plan) : 2^high a.p * stride a.p = a.w :=
  (stride_eq a.p).trans (width_eq _)

theorem valBound (a : Plan) (k t : Nat) :
    (a.value k t).natAbs ≤ a.w*(a.w*((height a.p*limit a.cap a.p)*(height a.p*limit a.cap a.p))) :=
  cyclic_bound (fun j => spectrum_bound a.left (k,j)) (fun j => spectrum_bound a.right (k,j)) _

def P : Known cap data p := (Fast.id _).fst.nat poly
def A : Known cap data (fun a => low a.p) := P.div (.nat _ 2)
def D : Known cap data (fun a => high a.p) := P.sub A
def T : Known cap data (fun a => next a.p) := A.add (.nat _ 2)
def L : Known cap data (fun a => length a.p) := Known.power2 A.fast lp
def H : Known cap data (fun a => height a.p) := Known.power2 D.fast dp
def W : Known cap data w := (Known.nat _ 2).mul ((Known.nat _ 2).mul L)
def S : Known cap data (fun a => stride a.p) :=
  Known.power2 (T.sub D).fast (np.mono fun _ => Nat.sub_le ..)
def F : Fast cap data f := (Fast.id _).snd.fst
def G : Fast cap data g := (Fast.id _).snd.snd
def test : Fast cap data split := (Known.nat _ 6).le P

theorem values : ShortTable (fun b : Plan × Nat => b.1.cap) (fun b => b.1.value b.2) := by
  have m := H.small.mul small
  have u := W.small.mul (W.small.mul (m.mul m))
  exact ShortTable.ofBound (u.reindex Prod.fst) fun b => valBound b.1 b.2

theorem short_rows : ShortTable cap (fun a => array (height a.p) a.w a.value) := by
  have m := H.small.mul small
  have u := W.small.mul (W.small.mul (m.mul m))
  exact ShortTable.ofBound u fun a => array_bound fun k _ t _ => valBound a k t

def pair_work : Work cap data (fun a => (a.x,a.y)) size :=
  (spectrum_work D.fast dp L S F sf (fun _ => Nat.pow_pos (by decide)) eq).both
    (spectrum_work D.fast dp L S G sg (fun _ => Nat.pow_pos (by decide)) eq)

end MSSC.Shifts.Plan
