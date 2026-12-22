module

public import RangeMode.CrossLayout

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

set_option exponentiation.threshold 1024

namespace Shape

theorem Bn (b : Shape) : b.e.B ≤ b.e.N :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (Nat.le_of_eq b.e.cover)
theorem Fn (b : Shape) : b.e.F ≤ b.e.N :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ b.e.dp) (Nat.le_of_eq b.e.volume)
theorem tn (b : Shape) : b.e.t ≤ b.e.N :=
  Nat.le_trans b.e.tiny (Nat.le_trans (Nat.le_self_pow (by decide : (1024:Nat) ≠ 0) _)
    (Nat.le_trans b.e.Dlarge b.e.DN))

theorem bigB {b : Shape} {k : Nat} (hk : k ≤ 512) : b.e.Z^k ≤ b.e.B :=
  Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk) b.e.Bwide

theorem cap (b : Shape) : b.s.U+1 ≤ b.R := by
  have ht : b.s.U ≤ b.e.t^3 := by
    rw [Nat.pow_succ',Nat.pow_two]
    exact Nat.mul_le_mul b.wt (Nat.mul_le_mul b.wt b.wt)
  have := b.e.ht
  rw [b.R_eq]
  apply Nat.le_trans _ (Nat.pow_le_pow_right b.e.tp (by decide : 4 ≤ 20))
  rw [Nat.pow_succ]
  have hh : 0 < b.e.t^3 := Nat.pow_pos b.e.tp
  have := Nat.mul_le_mul_left (b.e.t^3) b.e.ht
  omega

theorem R_small (b : Shape) : b.R ≤ b.e.B := by
  rw [b.R_eq]
  exact Nat.le_trans (Nat.pow_le_pow_left b.e.tiny 20) (bigB (by decide))

theorem mask (b : Shape) : b.s.N = 2^b.s.N.log2 := by
  change (2^b.e.L)^2*2^(20*b.e.r) = 2^((2^b.e.L)^2*2^(20*b.e.r)).log2
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.log2_two_pow]

theorem fit (b : Shape) : b.p.reserve+b.p.s.m+b.p.F+b.p.s.U ≤ b.p.s.C := by
  have hm : b.p.s.m ≤ b.e.N := by
    have hw : b.w ≤ b.p.Q := Nat.le_mul_of_pos_left _
      (Nat.mul_pos b.e.dp b.wp)
    rw [← b.total_eq,Grid.reserve,show b.p.Y=1 from rfl,Nat.mul_one,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hw
  have hu : b.s.U ≤ b.e.N := Nat.le_trans (Nat.le_trans (by have := b.cap; omega)
    b.R_small) b.Bn
  have ht : 4 ≤ b.e.N := Nat.le_trans (by have := b.e.ht; omega) b.tn
  rw [b.total_eq]
  change b.e.N + _ + b.e.F + b.s.U ≤ b.e.N^2
  rw [Nat.pow_two]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ ht)
  have := b.Fn; omega

theorem joint (b : Shape) : b.p.Joint b.e.config :=
  ⟨⟨b.mask,by rw [show b.p.Y=1 from rfl,Nat.mul_one]; exact b.enough,b.fit,b.depth,b.e.room⟩,rfl,rfl,b.Q_eq.trans b.e.frame_Q.symm⟩

theorem page (b : Shape) : b.s.page ≤ b.e.Z^41 := by
  have he : b.s.base = 2^(1+20*b.e.r+20*b.e.r) := by
    rw [Nat.pow_add,Nat.pow_add]; rfl
  rw [Spec.page,he,← Nat.pow_mul,Deep.Scheme.Z,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change (1+20*b.e.r+20*b.e.r)*b.w ≤ b.e.t*41
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 20]
  have h : b.e.r*b.w ≤ b.e.t :=
    Nat.le_trans (Nat.mul_le_mul_right _ b.jp') (Nat.le_of_eq ((Nat.mul_comm ..).trans b.wJ))
  have := b.wt; omega

theorem table (b : Shape) : b.s.tabSize ≤ b.e.B := by
  have hr : b.s.R ≤ b.e.Z^20 := by
    change b.R ≤ _
    rw [b.R_eq]; exact Nat.pow_le_pow_left b.e.tiny _
  rw [Spec.tabSize]
  apply Nat.le_trans (Nat.mul_le_mul hr (Nat.mul_le_mul b.page
    (Nat.mul_le_mul b.page (by have := b.e.wide; omega : 2 ≤ b.e.Z))))
  rw [← Nat.pow_succ,← Nat.pow_add,← Nat.pow_add]
  exact bigB (by decide)

theorem deltas (b : Shape) : (b.s.U+1)^b.s.w ≤ b.e.B := by
  have hu : b.s.U+1 ≤ b.s.base := Nat.le_trans b.cap
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) b.s.rp))
  exact Nat.le_trans (Nat.pow_le_pow_left hu _) (Nat.le_trans b.page (bigB (by decide)))

theorem lower (b : Shape) : b.s.w^b.s.w ≤ b.e.B := by
  have hw : b.s.w ≤ b.s.U := Nat.le_mul_of_pos_right _ (Nat.mul_pos b.wp b.wp)
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hw) _) b.deltas

end Shape

end RangeMode.Cross
