module

public import RangeMode.ContourGroup

@[expose] public section

namespace RangeMode.Contour
open Thin Packed

/-- The body is written sequentially. Unused slots are zero. -/
def payload (f : Values) (w : Nat) : Nat → Mem
  | 0 => fun _ => 0
  | g+1 => fun i =>
    if i < offset f w g then payload f w g i
    else if i < offset f w (g+1) then (lowWord f w g (i-offset f w g) : Int)
    else 0

theorem payload_at (f : Values) (w : Nat) {g b r : Nat} (hb : b < g) (hr : r < width f w b) :
    payload f w g (offset f w b+r) = lowWord f w b r := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [payload]
    dsimp only
    by_cases he : b = g
    · subst b
      rw [plus]
      simp [hr,show ¬offset f w g + r < offset f w g by omega]
    · have hd := ordered f w (b := b+1) (c := g) (by omega)
      rw [plus] at hd
      rw [ite_eq_left (by omega)]
      exact ih (by omega)

def rowWords (g : Nat) := g+(g+(g+(g+2*g)))
def rowMem (g w : Nat) (f : Values) : Mem :=
  append g (fun b => f (b*w)) (append g (fun b => width f w b)
    (append g (fun b => unary f w b)
      (append g (fun b => offset f w b) (payload f w g))))

def atGroup (g w : Nat) (tab m : Mem) (b j : Nat) :=
  let widths := view m g
  let marks := view widths g
  let ptr := view marks g
  let data := view ptr g
  let base := (m b).toNat
  let e := (widths b).toNat
  let x := (marks b).toNat
  let word := (data ((ptr b).toNat+j%e)).toNat
  base + select w tab x j * 2^e + lane (2^e) word (j/e)

theorem atGroup_ok {q w g b j : Nat} {f : Values} {m tab : Mem}
    (h : Row q f) (hw : 0 < w) (hg : q = g*w)
    (ht : Agrees (selWords w) tab (selTable w))
    (hm : Agrees (rowWords g) m (rowMem g w f))
    (hb : b < g) (hj : j < w) : atGroup g w tab m b j = f (b*w+j) := by
  have hp := left_part hm b hb
  have he := left_part (right_part hm) b hb
  have hx := left_part (right_part (right_part hm)) b hb
  have hu := left_part (right_part (right_part (right_part hm))) b hb
  have hr := Nat.mod_lt j (wp f w b)
  have hl := ordered f w (show b+1 ≤ g from hb)
  rw [plus] at hl
  have hy := budget h hw hg
  have hs : offset f w b + j%width f w b < 2*g := by omega
  have hd := right_part (right_part (right_part (right_part hm))) _ hs
  rw [payload_at f w hb hr] at hd
  simp only [atGroup,hp,he,hx,hu,hd,Int.toNat_natCast,unary,
    select_ok ht (hi_row h hw b) hj,lowWord_ok f b hj]
  exact combine h w b j

def atRow (g w : Nat) (tab m : Mem) (i : Nat) := atGroup g w tab m (i/w) (i%w)

theorem atRow_ok {q w g i : Nat} {f : Values} {m tab : Mem}
    (h : Row q f) (hw : 0 < w) (hg : q = g*w)
    (ht : Agrees (selWords w) tab (selTable w))
    (hm : Agrees (rowWords g) m (rowMem g w f)) (hi : i < q) :
    atRow g w tab m i = f i := by
  have hb : i/w < g := (Nat.div_lt_iff_lt_mul hw).mpr (hg ▸ hi)
  rw [atRow,atGroup_ok h hw hg ht hm hb (Nat.mod_lt i hw),Nat.div_add_mod']

theorem width_bound {q u : Nat} {f : Values} (h : Row q f) (hu : q ≤ 2^u) (w b : Nat) :
    width f w b ≤ u+1 := by
  have hv : change f w b / w ≤ 2^u := Nat.le_trans (Nat.div_le_self _ _)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (h.bound _) hu))
  by_cases ht : change f w b / w = 0
  · simp [width,ht]
  · have hx := Nat.log2_self_le ht
    have hh : (change f w b / w).log2 ≤ u :=
      Nat.le_of_not_gt fun hg =>
        Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hg) (Nat.le_trans hx hv)
    unfold width; omega

theorem payload_bound {q u M w : Nat} {f : Values} (h : Row q f) (hu : q ≤ 2^u)
    (hm : 2^(w+(u+1)) ≤ M) (g i : Nat) :
    0 ≤ payload f w g i ∧ payload f w g i < (M : Int) := by
  have hp : 0 < M := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hm
  induction g with
  | zero => simp [payload,hp]
  | succ g ih =>
    rw [payload]
    dsimp only
    split
    · exact ih
    split
    · exact uint (Nat.lt_of_lt_of_le (lowWord_bound _ _ _ _)
        (Nat.le_trans (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (width_bound h hu _ _) _)) hm))
    · omega

theorem row_fields {q u M g w : Nat} {f : Values} (h : Row q f)
    (hw : 0 < w) (hg : q = g*w) (hu : q ≤ 2^u)
    (hb : 2*g < M) (hm : 2^(w+(u+1)) ≤ M) (hs : 2^(2*w) ≤ M) :
    Unsigned (rowMem g w f) (rowWords g) M := by
  have hn : q < M := Nat.lt_of_le_of_lt hu (Nat.lt_of_lt_of_le
    (Nat.pow_lt_pow_right (by decide) (show u < w+(u+1) by omega)) hm)
  have he : u+1 < M := Nat.lt_of_le_of_lt (Nat.le_add_left _ w)
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self hm)
  apply unsigned_append
  · exact fun b _ => uint (Nat.lt_of_le_of_lt (h.bound _) hn)
  apply unsigned_append
  · exact fun b _ => uint (Nat.lt_of_le_of_lt (width_bound h hu _ _) he)
  apply unsigned_append
  · exact fun b _ => uint (Nat.lt_of_lt_of_le (Unary.chunk_lt _ _ _ _) hs)
  apply unsigned_append
  · exact fun b hb' => uint (Nat.lt_of_le_of_lt
      (Nat.le_trans (ordered f w (Nat.le_of_lt hb')) (budget h hw hg)) hb)
  exact fun _ _ => payload_bound h hu hm _ _

end RangeMode.Contour
