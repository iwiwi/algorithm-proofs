module

public import RangeMode.JumpLayer

@[expose] public section

namespace RangeMode.Jump
open Probe Packed Thin Digits Deep

def words (n pages t : Nat) := 1+(cells t+(pages+(size n+size n)))

def write (pages t : Nat) (f : Vec) : Mem :=
  let h := coarse t f
  let v := coarse t h
  let n := v pages
  append 1 (fun _ => n)
    (append (cells t) (table t)
      (append pages (fun j => v j)
        (append (size n) (layer pages t h) (layer (pages*t) t f))))

def read (pages t : Nat) (m : Mem) (i : Nat) :=
  let n := (m 0).toNat
  let tab := view m 1
  let top := view tab (cells t)
  let a := view top pages
  let b := view a (size n)
  if pages*t*t ≤ i then n
  else refineAt t n tab b i (refineAt t n tab a (i/t) (top (i/t/t)).toNat)

theorem read_eq {n pages t : Nat} {f : Vec} {m : Mem} (hf : BoundedRow f n)
    (hend : f (pages*t*t) = n) (hm : Agrees (words n pages t) m (write pages t f))
    (i : Nat) : read pages t m i = f i := by
  have hj : coarse t (coarse t f) pages = n := hend
  simp only [write,hj] at hm
  have he : (m 0).toNat = n := by rw [left_part hm _ (by decide),Int.toNat_natCast]
  simp only [read,he]
  split
  · rename_i hl
    have := hf.mono _ _ hl; have := hf.cap i; omega
  · rename_i hl
    have hi : i < pages*t*t := by omega
    have ht : 0 < t := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
    have hu := (Nat.div_lt_iff_lt_mul ht).mpr hi
    have hv := (Nat.div_lt_iff_lt_mul ht).mpr hu
    have hr := right_part hm
    have hb := right_part hr
    have hc := right_part hb
    rw [left_part hb _ hv,Int.toNat_natCast,
      entry_eq (hf.coarse t) hu (left_part hr) (left_part hc)]
    exact entry_eq hf hi (left_part hr) (right_part hc)

/-- A conservative charge for two local refinements including
header, mask, lookup table and payload reads on each level. -/
def ask (pages t : Nat) (m : Mem) (i : Nat) : Work Nat := ⟨read pages t m i,128⟩

theorem ask_ok {n pages t : Nat} {f : Vec} {m : Mem} (hf : BoundedRow f n)
    (hend : f (pages*t*t) = n) (hm : Agrees (words n pages t) m (write pages t f)) (i : Nat) :
    (ask pages t m i).val = f i ∧ (ask pages t m i).time ≤ 128 :=
  ⟨read_eq hf hend hm i,Nat.le_refl _⟩

end RangeMode.Jump
