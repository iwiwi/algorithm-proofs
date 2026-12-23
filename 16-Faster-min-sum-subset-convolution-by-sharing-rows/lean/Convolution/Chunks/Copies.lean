module

public import Convolution.Chunks.Frontier

@[expose] public section
set_option autoImplicit false

/-! The serial groups must pay even for copying long arrays of answers.
We use a common bound on group output length. -/

namespace MSSC.Chunks

def span (x : Input) := 2^x.n * (x.b+4)+1

theorem part_size (x : Input) (s : Mask) (h : s ∈ frontier x.n x.n) :
    Sized.size (part x s) ≤ span x := by
  change mass (part x s) (fun z => bits z.natAbs+1)+1 ≤ _
  unfold span part
  rw [mass_map]
  apply Nat.add_le_add_right
  apply Nat.le_trans (mass_bound (b:=x.b+4) ?_)
  · rw [length_cube]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  intro v hv
  have := (live h).1
  have e : (s++v).length = x.n := by
    rw [List.length_append,mem_cube.mp hv]; omega
  rw [← Wide.least_eq x _ e]
  have hm := (Wide.least_spec (Wide.costs_pos x (s++v))).1
  exact Nat.add_le_add_right (Wide.bit_bound (Wide.costs_bound x _ _ hm)) 1

theorem slack (n : Nat) : 3^n * 2^n ≤ (peakRate n * 4) * peakRate n := by
  have h : 257998897^n ≤ peakRate n * 2 * 100000000^n := by
    have v : 257998897^n < (peakRate n+1)*100000000^n := by
      unfold peakRate
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_self _)
    have := peak_positive n
    exact Nat.le_trans (Nat.le_of_lt v) (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 100000000) (n:=n*2))
  rw [← Nat.mul_pow,Nat.pow_mul,Nat.pow_two,← Nat.mul_pow,← Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 3*2*(100000000*100000000) ≤ 257998897*257998897) _)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul h h)
  exact Nat.le_of_eq (by rw [Nat.mul_pow 100000000 100000000,show 4=(2:Nat)*2 from rfl]; ac_rfl)

theorem all_copies (n i : Nat) : (frontier n i).length * 2^n ≤ peakRate n * 12 := by
  apply Nat.le_of_mul_le_mul_right _ (peak_positive n)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left (peakRate n)
      (Nat.pow_pos (by decide)))) (volume n i)))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (slack n))
  exact Nat.le_of_eq (by rw [show 12=(3:Nat)*4 from rfl]; ac_rfl)

theorem copies (x : Input) :
    (frontier x.n x.n).length * (span x + 1) ≤ charge x * 72 := by
  have h : x.b+4+2 ≤ factor x.b*6 := by have := linear_cost x.b; omega
  have he : span x+1 ≤ 2^x.n * (x.b+4+2) := by
    unfold span
    rw [Nat.mul_add _ (x.b+4)]
    have := Nat.pow_pos (n:=x.n) (by decide : 0 < 2)
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul (all_copies ..) h)
    (Nat.le_of_eq (by unfold charge; rw [show 72=(12:Nat)*6 from rfl]; ac_rfl))

theorem walk (x : Input) :
    mass ((frontier x.n x.n).map (part x)) (fun l => l.length+1) ≤ charge x*72 := by
  apply Nat.le_trans _ (copies x)
  rw [mass_map]
  apply mass_bound
  intro s _
  simp only [part,List.length_map,length_cube,span]
  apply Nat.add_le_add_right
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < x.b+4)) (Nat.le_succ _))

theorem serial_bill (x : Input) :
    (frontier x.n x.n).length * ((0+1)*(charge x+1)) ≤
      ((pace x.n+1)*charge x)*(3^11*2) := by
  have h : 0 < charge x := Nat.lt_of_lt_of_le (peak_positive _) (one _)
  rw [Nat.one_mul,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (count ..) (by omega)

theorem child (x : High) (s : Mask) (hs : s ∈ frontier x.val.n x.val.n) :
    (x.val.b+1)*2^pop s*3^(x.val.n-s.length) ≤ charge x.val * 4 := by
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (final hs) (quota_high x.property)))
  exact Nat.le_of_eq (by unfold charge factor; ac_rfl)

end MSSC.Chunks
