module

public import Convolution.Transform.Block

@[expose] public section
set_option autoImplicit false

/-! Fold the two parts of each block across the original cyclic
array. In the upper half, the low index supplies a carry. -/

namespace MSSC.Shifts

def foldBlocks (h l : Nat) (v : Nat → Nat → Int) (z : Nat) :=
  total (List.range h) fun k => total (List.range (2*l)) fun t =>
    if (k*l+t)%(h*l)=z then v k t else 0

theorem index_eq (h l i j a b : Nat) :
    ((i+j)%h*l+(a+b))%(h*l)=(i*l+a+(j*l+b))%(h*l) := by
  conv => lhs; rw [← Nat.mul_mod_mul_right,Nat.mod_add_mod,Nat.add_mul]
  congr 1
  ac_rfl

theorem carry (h l : Nat) (f g : Nat → Int) (i j z : Nat) :
    total (List.range (2*l)) (fun t =>
      if ((i+j)%h*l+t)%(h*l)=z then coefficient l f g i j t else 0) =
      total (List.range l) (fun a => total (List.range l) (fun b =>
        if (i*l+a+(j*l+b))%(h*l)=z then f (i*l+a)*g (j*l+b) else 0)) := by
  simp only [coefficient,total_gate]
  rw [total_rectangle]
  apply total_congr
  intro a ha
  apply total_congr
  intro b hb
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  rw [total_single List.nodup_range (List.mem_range.mpr (by omega : a+b<2*l))]
  · simp [index_eq]
  · intro t _ ht; simp [Ne.symm ht]

theorem assemble (h l : Nat) (hh : 0 < h) (f g : Nat → Int) :
    foldBlocks h l (combined h l f g) = cyclic (h*l) f g := by
  funext z
  unfold foldBlocks cyclic
  simp only [combined,total_gate,chunks h l]
  rw [exchange]
  apply total_congr
  intro i _
  conv => rhs; rw [total_swap]
  apply total_congr
  intro j _
  rw [total_single List.nodup_range (List.mem_range.mpr (Nat.mod_lt (i+j) hh))]
  · simp only [↓reduceIte]
    exact carry h l f g i j z
  · intro k _ hk
    simp [Ne.symm hk]

end MSSC.Shifts
