module

public import RangeMode.RiseStream

@[expose] public section

namespace RangeMode.Rise
open Probe Packed Thin Digits Deep

structure Codec where
  w : Nat
  B : Nat
  h : Nat
  hw : 0 < w
  hb : 0 < B

namespace Codec

def page (z : Codec) := z.w*z.w
def F (z : Codec) := z.h*z.w
def Q (z : Codec) := z.h*z.page
def cap (z : Codec) := z.page*z.B
def start (z : Codec) (i : Nat) := i/z.page*z.page
def row (z : Codec) (i : Nat) := i/z.w*z.w
def tail (z : Codec) (i : Nat) := z.row i + (z.w-1)
def level (z : Codec) (i : Nat) := i/z.w%z.w
def small (z : Codec) (g j : Nat) := g*z.page + j*z.w
def shift (z : Codec) (f : Vec) (g j : Nat) := rank f (z.small g j) - rank f (g*z.page)
def many (z : Codec) (f : Vec) (g j : Nat) :=
  rank f (z.small g j+(z.w-1)) - rank f (z.small g j)

def idAt (z : Codec) (f : Vec) (u : Nat) := position f z.Q u
def spot (z : Codec) (f : Vec) (u : Nat) := z.idAt f u % z.page
def extra (z : Codec) (f : Vec) (u : Nat) :=
  let a := z.idAt f u
  f a - f (z.start a)

theorem pp (z : Codec) : 0 < z.page := Nat.mul_pos z.hw z.hw

theorem inside (z : Codec) (i : Nat) :
    z.start i ≤ i ∧ i < z.start i + z.page := by
  have h := Nat.mod_lt i z.pp
  have he := Nat.div_add_mod' i z.page
  unfold start; omega

theorem section_eq (z : Codec) {i j : Nat} (hl : z.start i ≤ j)
    (hr : j < z.start i + z.page) : z.start j = z.start i := by
  have hu : j/z.page < i/z.page+1 := by
    rw [Nat.div_lt_iff_lt_mul z.pp,Nat.succ_mul]; exact hr
  have hb : i/z.page ≤ j/z.page := (Nat.le_div_iff_mul_le z.pp).mpr hl
  rw [start,start,show j/z.page = i/z.page by omega]

theorem small_eq (z : Codec) (i : Nat) : z.small (i/z.page) (z.level i) = z.row i := by
  rw [small,level,row,page,← Nat.div_div_eq_div_mul,← Nat.mul_assoc,← Nat.add_mul,
    Nat.div_add_mod']

theorem small_bound {z : Codec} {j : Nat} (hj : j < z.w) (g : Nat) :
    g*z.page ≤ z.small g j ∧ z.small g j + (z.w-1) < g*z.page + z.page := by
  have hs := Nat.mul_le_mul_right z.w hj
  change (j+1)*z.w ≤ z.page at hs
  rw [Nat.succ_mul] at hs
  unfold small; omega

theorem cuts {z : Codec} {i : Nat} (hi : i < z.Q) :
    z.start i ≤ z.row i ∧ z.row i ≤ i ∧ i ≤ z.tail i ∧ z.tail i < z.start i+z.page ∧
      z.start i+z.page ≤ z.Q := by
  have ha := small_bound (Nat.mod_lt (i/z.w) z.hw) (i/z.page)
  rw [← show z.level i = i/z.w%z.w from rfl,z.small_eq] at ha
  have h₁ : i < z.row i+z.w := by
    have := Nat.mod_lt i z.hw
    have := Nat.div_add_mod' i z.w
    unfold row; omega
  have h₂ : i/z.page < z.h := (Nat.div_lt_iff_lt_mul z.pp).mpr hi
  have h₃ : (i/z.page+1)*z.page ≤ z.Q := Nat.mul_le_mul_right z.page h₂
  rw [Nat.succ_mul] at h₃
  refine ⟨ha.1,Nat.div_mul_le_self _ _,?_,ha.2,h₃⟩
  unfold tail; omega

theorem shift_lt {z : Codec} (f : Vec) (g : Nat) {j : Nat} (hj : j < z.w) :
    z.shift f g j < z.page := by
  have ha := small_bound hj g
  have := rank_bounds f ha.1
  unfold shift; omega

theorem many_lt (z : Codec) (f : Vec) (g j : Nat) :
    z.many f g j < z.w := by
  have := rank_bounds f (Nat.le_add_right (z.small g j) (z.w-1))
  have := z.hw
  unfold many; omega

theorem spot_lt (z : Codec) (f : Vec) (u : Nat) : z.spot f u < z.page :=
  Nat.mod_lt _ z.pp

theorem extra_lt {z : Codec} {f : Vec} (h : Row f z.B z.F) (u : Nat) :
    z.extra f u < z.cap := by
  have ha := z.inside (z.idAt f u)
  have hb := h.reach _ _ ha.1
  have hl : (z.idAt f u - z.start (z.idAt f u))*z.B < z.cap :=
    Nat.mul_lt_mul_of_pos_right (by omega) z.hb
  dsimp only [extra]; omega

theorem stream_room {z : Codec} {f : Vec} (h : Row f z.B z.F) (i : Nat) :
    (rank f i + 1)/z.w + 1 < z.h + 3 := by
  have hf := h.at_most i
  have hp : rank f i+1 < (z.h+2)*z.w := by
    rw [Nat.add_mul]; unfold F at hf; have := z.hw; omega
  have := (Nat.div_lt_iff_lt_mul z.hw).mpr hp
  omega

end Codec

end RangeMode.Rise
