module

public import Fast.Reduced

@[expose] public section
namespace Fast.Shift
open Inv Inv.RAM Fast.Arith

/-- The table starts at the first cell beyond the division-free RAM. -/
def capacity (a : Inv.Scale) := 64*a.N
def d (a : Inv.Scale) := a.K+1
def R (a : Inv.Scale) := 2^d a
def lengthE := scratch+1
def offsetE := shl 3 (scratch+4)
def countE := pow2 (scratch+2)
def squareE (e : E) := E.read 30 (offsetE+e)
def digitE (e f : E) := shr (squareE (e+f) - squareE e - squareE f) 1

abbrev Fits (a : Inv.Scale) := Eval (wide a) (capacity a)

structure Squares (a : Inv.Scale) (v : Heap) : Prop where
  key : v 10 0=a.K
  values : ∀ i, i ≤ 4*a.N → v 30 (cells a+i)=i*i

variable {a : Inv.Scale} {r : Tape} {v : Heap} {e f : E} {x y i : ℕ}

theorem cap_pos (a : Inv.Scale) : 0 < capacity a := Nat.mul_pos (by decide) a.npos
theorem fits_address (a : Inv.Scale) : 32*capacity a ≤ 2^wide a := by
  have hl : 32*capacity a ≤ F a := by unfold capacity; have := Fsmall a; omega
  exact (small hl).le

theorem index_fit (hi : i ≤ 4*a.N) : cells a + i < capacity a := by
  unfold cells Inv.Scale.s capacity
  have := a.npos
  omega

theorem address_fit (hi : i ≤ 4*a.N) : cells a + i < 2^wide a :=
  small (by unfold cells Inv.Scale.s; have := Fsmall a; omega)

theorem square_fit (hi : i ≤ 4*a.N) : i*i < 2^wide a := by
  have := Fsmall a
  exact product (by omega) (by omega)

theorem digit_len (a : Inv.Scale) : d a < wide a := by
  rw [width_eq]; unfold d; omega

theorem radix (a : Inv.Scale) : R a = 2*a.N := by rw [R,d,pow_succ']; rfl

theorem full (a : Inv.Scale) : R a ^ 128 = 2 ^ wide a := by
  rw [R,← pow_mul,width_eq,d,mul_comm]

theorem constant (hi : i ≤ 4096) : Fits a r v (.lit i) i :=
  .lit (grows a (a.linear (by have := a.npos; omega)))
theorem one : Fits a r v 1 1 := constant (by decide)

theorem key_eval (h : v 10 0=a.K) : Fits a r v scratch a.K :=
  Eval.zero.load (cap_pos _) h (grows a (a.small a.kn.le))

theorem length_eval (h : v 10 0=a.K) : Fits a r v lengthE (d a) :=
  (key_eval h).add one ((digit_len a).trans Nat.lt_two_pow_self)

theorem offset_eval (h : v 10 0=a.K) : Fits a r v offsetE (cells a) := by
  have hh : a.K+4 < wide a := (kw a).trans (wwide a)
  have he := (key_eval (r:=r) h).add (constant (by decide)) (hh.trans Nat.lt_two_pow_self)
  have id : 3*2^(a.K+4) = cells a := by rw [pow_add,cells_eq]; ring
  rw [← id]
  exact left (constant (by decide)) he hh
    (by rw [id]; exact small (by have := Fsmall a; unfold cells Inv.Scale.s; omega))

theorem count_eval (h : v 10 0=a.K) : Fits a r v countE (4*a.N) := by
  have hh : a.K+2 < wide a := by rw [width_eq]; omega
  have he := (key_eval (r:=r) h).add (constant (by decide)) (hh.trans Nat.lt_two_pow_self)
  exact (he.pow hh).change (by rw [pow_add,Inv.Scale.N]; ring)

theorem square_eval (h : Squares a v) (he : Fits a r v e i) (hi : i ≤ 4*a.N) :
    Fits a r v (squareE e) (i*i) :=
  ((offset_eval h.key).add he (address_fit hi)).load (index_fit hi) (h.values i hi) (square_fit hi)

theorem digit_eval (h : Squares a v) (he : Fits a r v e x) (hf : Fits a r v f y)
    (hx : x < R a) (hy : y < R a) : Fits a r v (digitE e f) (x*y) := by
  rw [radix] at hx hy
  have hs : x+y ≤ 4*a.N := by omega
  have es := square_eval h (he.add hf (small (by have := Fsmall a; omega))) hs
  have ex := square_eval h he (by omega)
  have ey := square_eval h hf (by omega)
  have ed := right ((es.sub ex).sub ey) one (by rw [width_eq]; omega)
  refine ed.change ?_
  rw [show (x+y)*(x+y) = 2*(x*y)+y*y+x*x by ring,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)

end Fast.Shift
