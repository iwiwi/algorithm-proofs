module

public import Convolution.Transform.Invert

@[expose] public section
set_option autoImplicit false

/-!
A row has L useful positions, 2L output positions and 4L cyclic slots.
The extra half in each cyclic row is used to interpolate by subtraction.
-/

namespace MSSC.Shifts

def block (l : Nat) (f : Nat → Int) (i t : Nat) :=
  if t < l then f (i*l+t) else 0

def coefficient (l : Nat) (f g : Nat → Int) (i j t : Nat) :=
  total (List.range l) fun a => total (List.range l) fun b =>
    if a+b=t then f (i*l+a) * g (j*l+b) else 0

theorem cyclic_block (l : Nat) (f g : Nat → Int) (i j z : Nat) :
    cyclic (2*(2*l)) (block l f i) (block l g j) z = coefficient l f g i j z := by
  apply total_cut (by omega)
  · intro a ha
    apply total_cut (by omega)
    · intro b hb
      rw [Nat.mod_eq_of_lt (show a+b < 2*(2*l) by omega)]
      simp [block,ha,hb]
    · intro b hb
      simp [block,Nat.not_lt.mpr hb]
  · intro a ha
    simp [block,Nat.not_lt.mpr ha]

theorem opposite_block {l t : Nat} (ht : t < 2*l) (f g : Nat → Int) (i j : Nat) :
    opposite (2*l) (cyclic (2*(2*l)) (block l f i) (block l g j)) t =
      coefficient l f g i j t := by
  unfold opposite
  rw [cyclic_block,cyclic_block,Nat.mod_eq_of_lt (by omega : t < 2*(2*l)),
    Nat.mod_eq_of_lt (by omega : t+2*l < 2*(2*l))]
  suffices h : coefficient l f g i j (t+2*l) = 0 by rw [h,Int.sub_zero]
  apply total_vanish
  intro a ha
  apply total_vanish
  intro b hb
  have := List.mem_range.mp ha
  have := List.mem_range.mp hb
  exact ite_eq_right (by omega)

def combined (h l : Nat) (f g : Nat → Int) (k t : Nat) :=
  total (List.range h) fun i => total (List.range h) fun j =>
    if (i+j)%h=k then coefficient l f g i j t else 0

def read (h l : Nat) (w : Nat → Nat → Int) (k t : Nat) :=
  (w ((h-k)%h) t - w ((h-k)%h) (t+2*l)) / h

theorem recover (d l s : Nat) (hs : 2^d*s=2*(2*l)) (f g : Nat → Int) {k t : Nat}
    (hk : k < 2^d) (ht : t < 2*l) :
    let h := 2^d
    let m := 2*(2*l)
    let y := rowsProduct h m s (block l f) (block l g)
    read h l (transform h m s y) k t = combined h l f g k t := by
  dsimp only [read]
  have hv := inversion d s (2*l) hs (by omega) (block l f) (block l g) ((2^d-k)%2^d) t
  dsimp only at hv
  rw [hv]
  have hpos : (0:Int) < ↑(2^d : Nat) := by omega
  rw [Int.mul_ediv_cancel_left _ (Int.ne_of_gt hpos)]
  simp only [row_key hk,opposite_block ht,combined]

end MSSC.Shifts
