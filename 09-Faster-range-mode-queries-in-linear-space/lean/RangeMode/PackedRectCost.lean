module

public import RangeMode.PackedRect

@[expose] public section

namespace RangeMode.Packed.Rect.Shape

theorem limits {n b : Nat} {z : Plan} (p : Shape n b z) :
    n < z.Q*z.B ∧ z.Q*z.B ≤ 2*n ∧ z.s ≤ L n ∧ z.t ≤ L n := by
  have hu := p.upper
  have hw := z.head
  have ht := z.tw
  rw [p.grid]
  refine ⟨Nat.lt_log2_self,?_,?_,?_⟩
  · rw [L,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt p.hn))
  · unfold Plan.s; omega
  · omega

theorem base {n b : Nat} {z : Plan} (p : Shape n b z) :
    z.F*z.B*L n ≤ 32768*n*((L n).log2+1) := by
  calc
    _ ≤ z.F*z.B*(8192*z.W) := Nat.mul_le_mul_left _ p.wide
    _ = 8192*(z.Q*z.B)*z.H := by rw [z.lanes,z.q_eq]; ac_rfl
    _ ≤ 8192*(2*n)*(2*((L n).log2+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ p.limits.2.1) p.thin
    _ = _ := by rw [show 32768 = 8192*2*2 by decide]; ac_rfl

theorem space {n b : Nat} {z : Plan} (p : Shape n b z) :
    z.words n*(2^b)^2*(L n)^2 ≤ 2^38*n^2*((L n).log2+1)^2 ∧
      z.scratch ≤ 4096*n := by
  have hx := z.size n
  have hn := p.limits
  have hs := z.sq_le
  have hw : z.words n ≤ 135*z.N := by omega
  refine ⟨?_,by unfold Plan.scratch; omega⟩
  rw [← p.align]
  calc
    _ ≤ 135*z.N*z.B^2*(L n)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw)
    _ = 135*(z.F*z.B*L n)^2 := by rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two z.F,← Plan.N]; ac_rfl
    _ ≤ 135*(32768*n*((L n).log2+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.base _)
    _ ≤ _ := by
      rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem prep {n b : Nat} {z : Plan} (p : Shape n b z) :
    z.prepare n * 2^b ≤ 2^23*n^2*(L n)^3 := by
  obtain ⟨_,hh,hs,ht⟩ := p.limits
  rw [← p.align]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (z.prepare_bound n))
  calc
    _ = 2^21*(z.Q*z.B)^2*(L n*z.s*z.t) := by
      rw [z.d_eq,Nat.pow_two,Nat.pow_two]; unfold L; ac_rfl
    _ ≤ 2^21*(2*n)^2*(L n*L n*L n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) ht)
    _ = _ := by
      rw [Nat.mul_pow,← Nat.pow_two (L n),Nat.pow_succ (L n) 2,show 2^23 = 2^21*2^2 by decide]
      ac_rfl

theorem capacity {n b : Nat} {z : Plan} (p : Shape n b z) :
    z.N*z.N+100*z.N+z.words n+z.scratch < budget n := by
  have hp : n < 2^(L n) := Nat.lt_log2_self
  have hn := p.hn
  have hx := z.size n
  have hs := p.space.2
  have h1 := p.upper
  have h2 : z.N ≤ 2^(2*L n) := by
    rw [z.nb]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 := Nat.mul_le_mul h2 h2
  rw [← Nat.pow_add] at h3
  have h4 : 2^(2*L n) ≤ 2^(2*L n+2*L n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : 2^(L n) ≤ 2^(2*L n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h6 : 2^16*2^(2*L n+2*L n) ≤ budget n := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  omega

end RangeMode.Packed.Rect.Shape
