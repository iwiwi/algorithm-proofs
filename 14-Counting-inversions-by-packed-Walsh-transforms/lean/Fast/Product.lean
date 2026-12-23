module

public import Fast.Digits

@[expose] public section
namespace Fast.Shift
open Inv Inv.RAM Fast.Arith

/-- The two Horner expansions are syntax constructors. Their lengths
are absolute constants, independent of the input and word width. -/
def byDigit (e f : E) : ℕ → E
  | 0 => 0
  | i+1 => digitE (low e lengthE) f + shl (byDigit (shr e lengthE) f i) lengthE

def times (e f : E) : ℕ → E
  | 0 => 0
  | i+1 => byDigit e (low f lengthE) 128 + shl (times e (shr f lengthE) i) lengthE

variable {a : Inv.Scale} {r : Tape} {v : Heap} {e f : E} {x y i : ℕ}

theorem radix_pos (a : Inv.Scale) : 0 < R a := Nat.pow_pos (by decide)

theorem decompose (a : Inv.Scale) (x y : ℕ) :
    x%R a*y + (x/R a*y)*R a = x*y := by
  rw [show x/R a*y*R a = R a*(x/R a)*y by ring,← add_mul,Nat.mod_add_div]

theorem rest_bound (h : x < R a^(i+1)) : x / R a < R a^i := by
  rw [Nat.div_lt_iff_lt_mul (radix_pos a)]
  rwa [pow_succ] at h

theorem byDigit_eval (h : Squares a v) (he : Fits a r v e x) (hf : Fits a r v f y)
    (hx : x < R a^i) (hy : y < R a) (hw : x*y < 2^wide a) :
    Fits a r v (byDigit e f i) (x*y) := by
  induction i generalizing x e with
  | zero =>
    rw [pow_zero] at hx
    rw [show x=0 by omega,zero_mul]
    exact .zero
  | succ i ih =>
    have ed := length_eval (r:=r) h.key
    have el := low_eval he ed (digit_len a)
    have eh := right he ed (digit_len a)
    have ht := digit_eval h el hf (Nat.mod_lt _ (radix_pos _)) hy
    have eq := decompose a x y
    have hs : (x/R a*y)*R a < 2^wide a := by omega
    have hh := ih eh (rest_bound hx)
      ((Nat.le_mul_of_pos_right _ (radix_pos _)).trans_lt hs)
    exact (ht.add (left hh ed (digit_len a) hs) (eq.symm ▸ hw)).change eq

theorem times_eval (h : Squares a v) (he : Fits a r v e x) (hf : Fits a r v f y)
    (hy : y < R a^i) (hw : x*y < 2^wide a) :
    Fits a r v (times e f i) (x*y) := by
  induction i generalizing y f with
  | zero =>
    rw [pow_zero] at hy
    rw [show y=0 by omega,mul_zero]
    exact .zero
  | succ i ih =>
    have ed := length_eval (r:=r) h.key
    have el := low_eval hf ed (digit_len a)
    have eh := right hf ed (digit_len a)
    have eq : x*(y%R a) + x*(y/R a)*R a = x*y := by
      rw [mul_comm x (y%R a),mul_comm x (y/R a),decompose,mul_comm]
    have ht := byDigit_eval (i:=128) h he el (by rw [full]; exact he.word)
      (Nat.mod_lt _ (radix_pos _)) (by change x*(y%R a) < _; omega)
    have hs : x*(y/R a)*R a < 2^wide a := by omega
    have hh := ih eh (rest_bound hy)
      ((Nat.le_mul_of_pos_right _ (radix_pos _)).trans_lt hs)
    exact (ht.add (left hh ed (digit_len a) hs) (eq.symm ▸ hw)).change eq

end Fast.Shift
