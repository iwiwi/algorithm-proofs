module

public import RangeMode.CrossFund

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Shape

theorem sel (b : Shape) : Contour.selWords b.w ≤ b.e.N := by
  change 2^(2*b.w)*b.w ≤ _
  rw [Nat.mul_comm 2,Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) b.wt) _) (Nat.le_trans b.wt b.e.tiny))
  change b.e.Z^2*b.e.Z ≤ b.e.N
  rw [← Nat.pow_succ]
  exact Nat.le_trans (bigB (by decide)) b.Bn

theorem half_size (b : Shape) : b.p.halfSize = 7*b.e.N := by
  have hh : b.p.lineSize = 7*b.e.D := by
    change Contour.rowWords b.e.D+b.e.D = _
    unfold Contour.rowWords; omega
  rw [Grid.halfSize,hh,← b.e.volume]
  change b.e.F*(7*b.e.D) = _
  ac_rfl

theorem stores (b : Shape) : b.p.storeSize = 8*b.e.N := by
  have hh : b.p.s.batchSize = 8*(b.e.B*b.w) := by
    change b.e.B*b.w*5+b.w*(b.e.B+(b.e.B+b.e.B)) = _
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm b.w]
    omega
  rw [Grid.storeSize,hh,← b.total_eq,Grid.reserve,show b.p.Y=1 from rfl,Nat.mul_one]
  change b.p.groups*(8*(b.e.B*b.w)) = 8*(b.p.groups*b.w*b.e.B)
  ac_rfl

theorem low (b : Shape) : b.p.size ≤ 30*b.e.N := by
  have h : b.p.cells ≤ 15*b.e.N := by
    rw [Grid.cells,b.half_size]
    have : Contour.selWords b.p.s.w ≤ b.e.N := b.sel
    omega
  have hh : b.p.s.tabSize ≤ b.e.N := Nat.le_trans b.table b.Bn
  have := b.e.bp
  have := b.Bn
  rw [Grid.size,Grid.dirSpace,Grid.block,Grid.payloadSize,b.total_eq,b.stores]
  omega

theorem space (b : Shape) (n : Nat) : b.p.words b.e.config n ≤ 5*n+620*b.e.N := by
  have := b.low
  have := b.e.high_space
  change n+(n+(n+(n+n)))+
    (b.e.frame.p.D+(b.e.frame.upperSize b.e.B+b.p.size))
      +256+b.e.L^2*256 ≤ _
  rw [b.e.frame_D]; omega

def cost (c : Bulk.Core) := 406000+4*Deep.Scheme.charge c
theorem time (b : Shape) :
    b.e.config.frame.highTime b.e.config.B+10000*b.e.config.B+3000 ≤ cost b.e.c*b.e.B := by
  change b.e.frame.highTime b.e.B+10000*b.e.B+3000 ≤ _
  have := b.e.time_le
  rw [cost,Nat.add_mul]
  rw [Nat.add_mul] at this
  omega

theorem balance (b : Shape) : b.e.B^2*b.e.t^3 = b.e.N*b.e.S*b.J^2 := by
  rw [Nat.pow_succ b.e.t,← Nat.mul_assoc,← Nat.mul_pow,b.e.Bt,← b.e.volume',
    Nat.mul_pow,Nat.pow_two b.e.S,← b.XJ]
  ac_rfl

theorem rate {b : Shape} {n L : Nat} (h : b.e.N ≤ 4*n)
    (hf : L ≤ 2*factor b.e.c*b.e.t) (hs : b.e.S ≤ 2*(height L+1))
    (hj : b.J ≤ 2*(L.log2+1)) :
    b.e.B^2*L^3 ≤ (2*factor b.e.c)^3*32*n*(height L+1)*(L.log2+1)^2 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 3))
  rw [Nat.mul_pow,Nat.mul_left_comm,b.balance]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h hs)
    (Nat.pow_le_pow_left hj 2)))
  exact Nat.le_of_eq (by
    rw [Nat.mul_pow 2 (L.log2+1),show (32:Nat) = 4*2*2^2 by decide]
    ac_rfl)

end Shape

end RangeMode.Cross
