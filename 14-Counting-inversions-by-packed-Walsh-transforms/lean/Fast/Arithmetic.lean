module

public import Fast.Wide

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

/-- All expressions in this module expand to reads, arithmetic, comparisons,
and shifts. The iteration counts are fixed when code is built. -/
def limbE (y : E) (i : ℕ) := low (shr y (E.lit i * bitsE)) bitsE
def offerE (y : E) (i : ℕ) :=
  E.read 28 (radixE+limbE y i) + less 0 (limbE y i)*(E.lit i*bitsE)
def scanE (y : E) : ℕ → E
  | 0 => 0
  | i+1 => offerE y i + (scanE y i - offerE y i)
def shiftE (y : E) := widthE - scanE y 16
def normE (y : E) := shl y (shiftE y)
def dropE := widthE - (bitsE+1)
def gainE := precE - (widthE-1+bitsE)
def topE (d : E) := shr d dropE
def seedE (d : E) := shl (.read 29 (radixE + (topE d - radixE + 1))) gainE
def refineE (d r : E) := shr (r * (2*scaleE - d*r)) precE
def approxE (d : E) : ℕ → E
  | 0 => seedE d
  | i+1 => refineE d (approxE d i)
def estimateE (x y : E) := shr (x * approxE (normE y) 4) (precE - shiftE y)
def divideE (x y : E) :=
  let q := estimateE x y
  q + (1 - less x ((q+1)*y))
def remainE (x y : E) := x - divideE x y*y

variable {a : Inv.Scale} {x y i j d z : ℕ} {r : Tape} {m : Heap} {e f : E}

theorem tableCell (hi : i ≤ B a) : B a + i < cells a := by
  have hp := bp a
  rw [cells,← B_eq]
  omega

theorem tableAddress (hi : i ≤ B a) : B a + i < 2^wide a :=
  small (by have := BF a; omega)

theorem shiftBound (h : i < 16) : i * bits a < wide a := by
  have he : i*bits a ≤ 16*bits a := Nat.mul_le_mul_right _ h.le
  unfold bits at he
  unfold bits wide Inv.Scale.w
  omega

theorem limb_eval (h : Tables a m) (he : Check a r m e y) (hi : i < 16) :
    Check a r m (limbE e i) (limb a y i) := by
  have hw := shiftBound (a:=a) hi
  have es := (constant (a:=a) (r:=r) (m:=m) (show i ≤ 4096 by omega)).mul (bits_eval h.key)
    (hw.trans (Nat.lt_two_pow_self))
  exact low_eval (right he es hw) (bits_eval h.key) ((kw a).trans (wwide a))

theorem offer_eval (h : Tables a m) (he : Check a r m e y) (hy : y < 2^a.w)
    (hi : i < 16) : Check a r m (offerE e i) (offer a y i) := by
  have hw := shiftBound (a:=a) hi
  have eb := limb_eval h he hi
  have hl : limb a y i ≤ B a := (Nat.mod_lt _ (bp _)).le
  have el := ((radix_eval h.key).add eb (tableAddress hl)).load (b:=28)
    (tableCell hl) (h.lengths _ hl) (small (by
      have := (length_mono (show limb a y i ≤ y from
        (Nat.mod_le _ _).trans (Nat.div_le_self _ _))).trans (len_le hy)
      exact this.trans (wF a)))
  have ef := (Eval.zero.test eb)
  have es := (constant (a:=a) (r:=r) (m:=m) (show i ≤ 4096 by omega)).mul (bits_eval h.key)
    (hw.trans Nat.lt_two_pow_self)
  have eo := ((offer_le a y i).trans (len_le hy)).trans (wF a)
  have eq : (if 0 < limb a y i then 1 else 0) * (i*bits a) ≤ offer a y i :=
    Nat.le_add_left _ _
  exact el.add (ef.mul es (small (eq.trans eo))) (small eo)

theorem scan_eval (h : Tables a m) (he : Check a r m e y) (hy : y < 2^a.w)
    (hi : i ≤ 16) : Check a r m (scanE e i) (scan a y i) := by
  induction i with
  | zero => exact .zero
  | succ i ih =>
    have ho := offer_eval h he hy hi
    have hw := ((scan_le a y (i+1)).trans (len_le hy)).trans (wF a)
    exact ho.add ((ih (by omega)).sub ho) (small hw)

theorem shift_eval (h : Tables a m) (he : Check a r m e y) (hy : y < 2^a.w) :
    Check a r m (shiftE e) (shift a y) :=
  (width_eval h.key).sub ((scan_eval h he hy le_rfl).change (scan_exact hy))

theorem norm_eval (h : Tables a m) (he : Check a r m e y) (hy : y < 2^a.w)
    (hp : 0 < y) : Check a r m (normE e) (norm a y) :=
  left he (shift_eval h he hy) (by have := triple a; unfold shift; unfold P at *; omega)
    (grows a (normal_of hp hy).2)

theorem seed_eval (h : Tables a m) (he : Check a r m e d) (hd : Normal a d) :
    Check a r m (seedE e) (seedAt a d) := by
  have ht := triple a
  have hz : a.w < wide a := by unfold P at ht; omega
  have eb := bits_eval (r:=r) h.key
  have ew := width_eval (r:=r) h.key
  have es := ew.sub (eb.add one (small ((kw a).trans (wF a))))
  have et : Check a r m (topE e) (top a d) := right he es (by unfold drop; omega)
  have hl : top a d-B a+1 ≤ B a := by have := hd.interval; omega
  have sb : B a ≤ F a := by have := BF a; omega
  have ek := radix_eval (r:=r) h.key
  have en := (et.sub ek).add one (small (hl.trans sb))
  have eq := (ek.add en (tableAddress hl)).load (b:=29)
    (tableCell hl) (h.reciprocals _ hl) (small ((guess_bound _ _).trans sb))
  have ea := (ew.sub one).add eb (medium (by have := wF a; have := kw a; omega))
  have eg := (prec_eval h.key).sub ea
  exact left eq eg (by unfold gain; omega) (small (approx_le hd 0))


theorem approx_eval (h : Tables a m) (he : Check a r m e d) (hd : Normal a d) (i : ℕ) :
    Check a r m (approxE e i) (approx a d i) := by
  induction i with
  | zero => exact seed_eval h he hd
  | succ i ih =>
    have hr := approx_le hd i
    have hd' := hd.2.le.trans (fw a)
    have hm : approx a d i ≤ 2*F a := by omega
    have ep := he.mul ih (product (by omega) hm)
    have es := (two (r:=r)).mul (scale_eval h.key) (medium (le_refl _))
    have et := es.sub ep
    exact right (ih.mul et (product hm (Nat.sub_le _ _))) (prec_eval h.key) (triple _)

theorem estimate_eval (h : Tables a m) (he : Check a r m e x) (hf : Check a r m f y)
    (hx : x < 2^a.w) (hy : y < 2^a.w) (hp : 0 < y) :
    Check a r m (estimateE e f) (estimate a x y) := by
  have hd := normal_of hp hy
  have ha := approx_eval h (norm_eval h hf hy hp) hd 4
  have h1 := hx.le.trans (fw a)
  have h2 := approx_le hd 4
  have hu := he.mul ha (product (by omega : x ≤ 2*F a) (by omega))
  exact right hu ((prec_eval h.key).sub (shift_eval h hf hy))
    ((Nat.sub_le _ _).trans_lt (triple a))

theorem divide_eval (h : Tables a m) (he : Check a r m e x) (hf : Check a r m f y)
    (hx : x < 2^a.w) (hy : y < 2^a.w) (hp : 0 < y) :
    Check a r m (divideE e f) (x/y) := by
  have ht := estimate_eval h he hf hx hy hp
  have hq := (Nat.le_mul_of_pos_right _ hp).trans (estimate_limits hx hy hp).1
  have heq := quotient hx hy hp
  have hs : estimate a x y + 1 ≤ F a := (hq.trans_lt hx).trans_le (fw a)
  have hy' := hy.le.trans (fw a)
  have hu := (ht.add one (small hs)).mul hf
    (product (by omega : estimate a x y + 1 ≤ 2*F a) (by omega))
  have hc : correct x y (estimate a x y) < 2^wide a := by
    rw [heq]
    exact (Nat.div_le_self _ _).trans_lt he.word
  exact (ht.add (one.sub (he.test hu)) hc).change heq

theorem remain_eval (h : Tables a m) (he : Check a r m e x) (hf : Check a r m f y)
    (hx : x < 2^a.w) (hy : y < 2^a.w) (hp : 0 < y) :
    Check a r m (remainE e f) (x%y) := by
  have hm : x/y*y < 2^wide a := by rw [mul_comm]; exact (Nat.mul_div_le _ _).trans_lt he.word
  rw [Nat.mod_eq_sub_div_mul]
  exact he.sub ((divide_eval h he hf hx hy hp).mul hf hm)
end Fast.Arith
