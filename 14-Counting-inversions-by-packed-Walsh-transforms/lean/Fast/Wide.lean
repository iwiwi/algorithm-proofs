module

public import Fast.Quotient

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

/-- Bank ten has a reserved length cell at zero. No other bank is shifted. -/
def reserve (b : Bank) : ℕ := if b=10 then 1 else 0

def Agrees (a : Inv.Scale) (m v : Heap) : Prop :=
  ∀ b i, i < a.s → v b (i+reserve b)=m b i

structure Tables (a : Inv.Scale) (v : Heap) : Prop where
  key : v 10 0=a.K
  lengths : ∀ i, i ≤ B a → v 28 (B a+i)=lengthOf i
  reciprocals : ∀ i, i ≤ B a → v 29 (B a+i)=guess a i

abbrev Check (a : Inv.Scale) := Eval (wide a) (cells a)

variable {a : Inv.Scale} {x y i : ℕ} {r : Tape} {m v : Heap} {e f : E}

theorem wwide (a : Inv.Scale) : a.w ≤ wide a := Nat.le_mul_of_pos_left _ (by decide)

theorem grows (a : Inv.Scale) (h : x < 2^a.w) : x < 2^wide a :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (wwide a))

theorem fw (a : Inv.Scale) : 2^a.w ≤ F a :=
  Nat.pow_le_pow_right (by decide) (by unfold P; omega)

theorem smallF (a : Inv.Scale) : 2*F a*(2*F a) < 2^wide a := by
  rw [F,← pow_succ',← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold P wide
  have := wp a
  omega

theorem product (hx : x ≤ 2*F a) (hy : y ≤ 2*F a) : x*y < 2^wide a :=
  (Nat.mul_le_mul hx hy).trans_lt (smallF a)

theorem medium (h : x ≤ 2*F a) : x < 2^wide a :=
  (Nat.le_mul_of_pos_right x (show 0 < 2*F a by have := fp a; omega)).trans_lt
    (product h le_rfl)

theorem small (h : x ≤ F a) : x < 2^wide a := medium (by omega)

theorem Fsmall (a : Inv.Scale) : 4096*a.N ≤ F a :=
  (a.linear (le_refl _)).le.trans (fw a)

theorem wF (a : Inv.Scale) : a.w ≤ F a :=
  (Nat.lt_two_pow_self).le.trans (fw a)

theorem BF (a : Inv.Scale) : 2*B a ≤ F a := by
  rw [B_eq, Inv.Scale.s]
  apply le_trans _ (Fsmall a)
  omega

theorem triple (a : Inv.Scale) : P a < wide a := by
  have := wp a; unfold P wide; omega

theorem kcheck (h : m 10 0=a.K) : Check a r m scratch a.K :=
  Eval.zero.load (by have := bp a; unfold cells; rw [← B_eq]; omega) h
    (grows a (a.small a.kn.le))

theorem constant (h : i ≤ 4096) : Check a r m (.lit i) i :=
  .lit (grows a (a.linear (by have := a.npos; omega)))

theorem one : Check a r m 1 1 := constant (by decide)
theorem two : Check a r m 2 2 := constant (by decide)

def widthE := (16:E)*(scratch+1)
def bitsE := scratch+4
def radixE := pow2 bitsE
def precE := (3:E)*widthE
def scaleE := pow2 precE

theorem width_eval (h : m 10 0=a.K) : Check a r m widthE a.w := by
  have hk := (kcheck (r:=r) h).add one (grows a (a.small a.kn))
  exact (constant (by decide : 16 ≤ 4096)).mul hk (small (wF a))

theorem bits_eval (h : m 10 0=a.K) : Check a r m bitsE (bits a) :=
  (kcheck h).add (constant (by decide)) (small ((show bits a < a.w from kw a).le.trans (wF a)))

theorem radix_eval (h : m 10 0=a.K) : Check a r m radixE (B a) :=
  (bits_eval h).pow ((kw a).trans (wwide a))

theorem prec_eval (h : m 10 0=a.K) : Check a r m precE (P a) :=
  (constant (by decide : 3 ≤ 4096)).mul (width_eval h) (Nat.lt_two_pow_self.trans' (triple a))

theorem scale_eval (h : m 10 0=a.K) : Check a r m scaleE (F a) :=
  (prec_eval h).pow (triple a)

def shr (e f : E) := E.bin .shr e f
def shl (e f : E) := E.bin .shl e f
def low (e f : E) := e - shl (shr e f) f

variable {w s : ℕ}

theorem right (h : Eval w s r m e x) (h' : Eval w s r m f y) (hy : y < w) :
    Eval w s r m (shr e f) (x/2^y) := by
  have hc : Op.act x y .shr < 2^w := by
    rw [Op.act,Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt h.word
  exact (Eval.bin (op:=.shr) h h' hy hc).change (Nat.shiftRight_eq_div_pow _ _)

theorem left (h : Eval w s r m e x) (h' : Eval w s r m f y) (hy : y < w)
    (hw : x*2^y < 2^w) : Eval w s r m (shl e f) (x*2^y) := by
  have hc : Op.act x y .shl < 2^w := by rw [Op.act,Nat.shiftLeft_eq]; exact hw
  exact (Eval.bin (op:=.shl) h h' hy hc).change (Nat.shiftLeft_eq _ _)

theorem low_eval (h : Eval w s r m e x) (h' : Eval w s r m f y) (hy : y < w) :
    Eval w s r m (low e f) (x%2^y) := by
  have ht := left (right h h' hy) h' hy ((Nat.div_mul_le_self _ _).trans_lt h.word)
  exact (h.sub ht).change (by rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm])

end Fast.Arith
