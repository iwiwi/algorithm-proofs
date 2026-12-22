module

public import RangeMode.JumpWeight

@[expose] public section

namespace RangeMode.Jump
open Probe Packed Thin Digits Deep

/-- All rising blocks have different first values. The position of
the rth rise is represented by an answer in slot base+r-1. -/
def record (q t : Nat) (f : Vec) (x : Nat) : Mem :=
  let u := owner q t f x
  let g := piece t f u
  fun j => if j = 0 then u else if j = 1 then maskWord t (change g)
    else g (Rise.position g t (x+1-g 0))

def layer (q t : Nat) (f : Vec) : Mem := pack 3 (record q t f)
def size (n : Nat) := n*3

def refineAt (t n : Nat) (tab m : Mem) (i y : Nat) : Nat :=
  let h := view m (y*3)
  if n ≤ y then y
  else if (h 0).toNat = i/t then
    let r := pop t tab (h 1).toNat (i%t)
    if r = 0 then y else (view m ((y+r-1)*3) 2).toNat
  else y

theorem entry_eq {n q t i : Nat} {tab m : Mem} {f : Vec}
    (h : BoundedRow f n) (hi : i < q*t)
    (ht : Agrees (cells t) tab (table t))
    (hm : Agrees (size n) m (layer q t f)) :
    refineAt t n tab m i (coarse t f (i/t)) = f i := by
  let u := i/t
  let a := i%t
  let g := piece t f u
  let y := f (u*t)
  let r := Rise.rank g a
  have hp : 0 < t := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  have hu : u < q := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have ha : a < t := Nat.mod_lt i hp
  have hg : BoundedRow g n := h.piece t u
  have h₀ : g 0 = y := by simp [g,piece,y]
  have h₁ : g a = f i := by
    change f (i/t*t+i%t) = f i
    rw [Nat.div_add_mod']
  have hy : y+r ≤ f i := by
    have := grew hg a
    rw [h₀,h₁] at this; exact this
  have he : r = 0 → y = f i := by
    intro hr
    rw [← h₀,← h₁]
    exact hg.row.equal (show Rise.rank g 0 = r by rw [Rise.rank,hr])
  have hx : f i ≤ f ((u+1)*t) := by
    apply h.mono; rw [Nat.succ_mul]
    have : i = u*t+a := (Nat.div_add_mod' _ _).symm
    omega
  have hn := h.cap i
  have ho (z : Nat) (hl : y ≤ z) (hb : z < f i) : owner q t f z = u :=
    owns h hu hl (Nat.lt_of_lt_of_le hb hx)
  have hm' (z : Nat) (hz : z < n) := pack_at hm hz
  change refineAt _ _ _ _ _ y = _
  dsimp only [refineAt]
  by_cases hh : n ≤ y
  · rw [ite_eq_left hh]; omega
  rw [ite_eq_right hh]
  have ha0 : (view m (y*3) 0).toNat = owner q t f y := by
    rw [hm' y (by omega) 0 (by decide)]; exact Int.toNat_natCast _
  rw [ha0]
  split
  · rename_i howner
    change owner q t f y = u at howner
    have ha1 : (view m (y*3) 1).toNat = maskWord t (change g) := by
      rw [hm' y (by omega) 1 (by decide),record,howner]
      exact Int.toNat_natCast _
    rw [ha1,pop_at ht (show i%t < t from ha)]
    change (if r = 0 then y else (view m ((y+r-1)*3) 2).toNat) = _
    split
    · exact he (by assumption)
    · have hpos := ho (y+r-1) (by omega) (by omega)
      rw [hm' _ (by omega) 2 (by decide),record,hpos]
      change ((g (Rise.position g t (y+r-1+1-g 0)) : Int)).toNat = _
      rw [Int.toNat_natCast,h₀,show y+r-1+1-y = r by omega]
      exact (hg.row.same ha).trans h₁
  · rename_i hne
    by_cases hl : y < f i
    · exact False.elim (hne (ho y (Nat.le_refl _) hl))
    · omega

end RangeMode.Jump
