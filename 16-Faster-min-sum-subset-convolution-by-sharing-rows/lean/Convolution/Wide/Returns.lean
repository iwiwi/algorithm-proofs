module

public import Convolution.Wide.Groups

@[expose] public section
set_option autoImplicit false

/-! The width charged on copying a group includes every output bit. -/

namespace MSSC.Wide

def span (x : Input) := 2^tailBits x.n * (x.b+4)+1

theorem block_size (x : Input) (u : Mask) (h : u ∈ cube (batchBits x.n)) :
    Sized.size (block x u) ≤ span x := by
  change mass (block x u) (fun z => bits z.natAbs+1)+1 ≤ _
  unfold block span
  rw [mass_map,← length_cube (tailBits x.n)]
  apply Nat.add_le_add_right
  apply mass_bound
  intro v hv
  have e : (u++v).length = x.n := by
    rw [List.length_append,mem_cube.mp h,mem_cube.mp hv,parts]
  rw [← least_eq x _ e]
  have hm := (least_spec (costs_pos x (u++v))).1
  exact Nat.add_le_add_right (bit_bound (costs_bound x _ _ hm)) 1

theorem denom (x : Input) : 0 < allowance x :=
  Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (peak_positive _)

theorem copies (x : Input) : 2^batchBits x.n * (span x+1) ≤ allowance x * 6 := by
  have h : x.b+4+2 ≤ (x.b+1)^2*6 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (x.b+1)
    omega
  have he : span x+1 ≤ 2^tailBits x.n * (x.b+4+2) := by
    unfold span; rw [Nat.mul_add _ (x.b+4)]
    have := Nat.pow_pos (n:=tailBits x.n) (by decide : 0 < 2)
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [← Nat.mul_assoc,← Nat.pow_add,parts]
  exact Nat.le_trans (Nat.mul_le_mul (cube_peak _) h)
    (Nat.le_of_eq (by unfold allowance; ac_rfl))

theorem walk (x : Input) :
    mass ((cube (batchBits x.n)).map (block x)) (fun l => l.length+1) ≤ allowance x*6 := by
  apply Nat.le_trans _ (copies x)
  rw [mass_map,← length_cube (batchBits x.n)]
  apply mass_bound
  intro u _
  simp only [block,List.length_map,length_cube,span]
  exact Nat.add_le_add_right (Nat.le_trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < x.b+4)) (Nat.le_succ _)) 1

theorem serial_bill (x : Input) :
    2^batchBits x.n * ((0+1)*(allowance x+1)) ≤ ((pace x.n+1)*allowance x)*2 := by
  have h := denom x
  rw [Nat.one_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_trans (groups _) (Nat.le_succ _)) (by omega)

theorem child (x : High) (u : Mask) (hu : u ∈ cube (batchBits x.val.n)) :
    (x.val.b+1)*2^pop u*3^tailBits x.val.n ≤ allowance x.val * 3^30 := by
  have hs := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_trans (pop_le u) (Nat.le_of_eq (mem_cube.mp hu)))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans (Nat.mul_le_mul_right _ hs) (expensive x.property)))
  exact Nat.le_of_eq (by unfold allowance; rw [Nat.pow_two]; ac_rfl)

end MSSC.Wide
