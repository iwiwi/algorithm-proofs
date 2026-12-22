module

public import RangeMode.ContourSelect

@[expose] public section

/-! A local Elias–Fano code for one group. The low bits are striped
cyclically over exactly e words so a field never straddles two cells. -/
namespace RangeMode.Contour
open Probe Thin Packed

abbrev Values := Nat → Nat

structure Row (q : Nat) (f : Values) : Prop where
  mono : ∀ i j, i ≤ j → f i ≤ f j
  bound : ∀ i, f i ≤ q

def change (f : Values) (w b : Nat) := f ((b+1)*w)-f (b*w)
def width (f : Values) (w b : Nat) := (change f w b/w).log2+1
def offset (f : Values) (w b : Nat) := total b (width f w)
def rel (f : Values) (w b j : Nat) := f (b*w+j)-f (b*w)
def hi (f : Values) (w b j : Nat) := rel f w b j / 2^(width f w b)
def lo (f : Values) (w b j : Nat) := rel f w b j % 2^(width f w b)
def unary (f : Values) (w b : Nat) := Unary.chunk w (hi f w b) (2*w) 0

theorem wp (f : Values) (w b : Nat) : 0 < width f w b := Nat.zero_lt_succ _

theorem plus (f : Values) (w b : Nat) :
    offset f w (b+1) = offset f w b + width f w b := by rw [offset,total]; rfl

theorem ordered (f : Values) (w : Nat) {b c : Nat} (h : b ≤ c) :
    offset f w b ≤ offset f w c := by
  rw [show c = b+(c-b) by omega]
  unfold offset
  rw [Mix.total_plus]; omega

theorem log_le (x : Nat) : x.log2 ≤ x := by
  cases x with
  | zero => decide
  | succ x =>
    have hx := Nat.log2_self_le (by omega : x+1 ≠ 0)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hx

theorem budget {q w g : Nat} {f : Values} (h : Row q f) (hw : 0 < w) (hg : q = g*w) :
    offset f w g ≤ 2*g := by
  have he := telescope (x := fun b => f (b*w))
    (fun b => h.mono _ _ (Nat.mul_le_mul_right _ (Nat.le_succ b))) g
  have hc : total g (change f w) ≤ q :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq he)) (h.bound _)
  have hl (b : Nat) : width f w b * w ≤ change f w b + w := by
    rw [width,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_right _ (log_le _))
      (Nat.div_mul_le_self _ _)) _
  have hh := total_le (n := g) (fun b _ => hl b)
  rw [Corner.sum_times,total_add,total_const] at hh
  apply Nat.le_of_mul_le_mul_right _ hw
  rw [Nat.mul_assoc]; unfold offset; omega

theorem hi_row {q w : Nat} {f : Values} (h : Row q f) (hw : 0 < w) (b : Nat) :
    Unary.Row w (hi f w b) := by
  constructor
  · intro i j hij _
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (h.mono _ _ (Nat.add_le_add_left hij _)) _)
  · intro j hj
    have hx : rel f w b j ≤ change f w b := by
      rw [rel,change,Nat.succ_mul]
      exact Nat.sub_le_sub_right (h.mono _ _ (Nat.add_le_add_left hj _)) _
    have he : change f w b / w < 2^(width f w b) := Nat.lt_log2_self
    rw [Nat.div_lt_iff_lt_mul hw,Nat.mul_comm _ w] at he
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
      (Nat.lt_of_le_of_lt hx he))

def lowWord (f : Values) (w b r : Nat) :=
  let e := width f w b
  encode (2^e) (w/e+1) (fun x => lo f w b (x*e+r))

theorem lowWord_bound (f : Values) (w b r : Nat) :
    lowWord f w b r < 2^(w+width f w b) := by
  let e := width f w b
  have hl : lowWord f w b r < (2^e)^(w/e+1) :=
    encode_lt (fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [← Nat.pow_mul] at hl
  apply Nat.lt_of_lt_of_le hl
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ,Nat.mul_comm e (w/e)]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem lowWord_ok (f : Values) {w j : Nat} (b : Nat) (hj : j < w) :
    let e := width f w b
    lane (2^e) (lowWord f w b (j%e)) (j/e) = lo f w b j := by
  let e := width f w b
  have hl : j/e < w/e+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hj))
  have hx : ∀ x < w/e+1, lo f w b (x*e+j%e) < 2^e :=
    fun _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide))
  dsimp only [lowWord]
  rw [read_lane hx hl,Nat.div_add_mod']

theorem combine {q : Nat} {f : Values} (h : Row q f) (w b j : Nat) :
    f (b*w)+hi f w b j*2^(width f w b)+lo f w b j = f (b*w+j) := by
  rw [Nat.add_assoc,hi,lo,Nat.div_add_mod',rel]
  exact Nat.add_sub_of_le (h.mono _ _ (by omega))

end RangeMode.Contour
