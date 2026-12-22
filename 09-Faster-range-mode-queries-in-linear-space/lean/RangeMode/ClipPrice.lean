module

public import RangeMode.ClipLookup

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Index

def scale (z : Index) := 2^z.d
def bound (z : Index) (l r f : Items) :=
  l.n+r.n+z.scale*(z.t*z.t+zeta z.d*f.n+z.t*l.trueHits r)

theorem sp' (z : Index) : 0 < z.scale := Nat.pow_pos (by decide)
theorem wide (z : Index) : 256 ≤ z.t := Nat.pow_le_pow_right (by decide : 0 < 2) z.large
theorem coins (z : Index) : zeta z.d ≤ z.scale := by
  apply Nat.pow_le_pow_right (by decide); unfold Ladder.half; omega

theorem capacity {z : Index} {f : Items} (hf : z.small f) :
    (z.tileF f).q.m ≤ z.t*z.t + 2*f.n := by
  have hh := Atlas.exact_e hf hf
  rw [Nat.max_self,Atlas.shape,Nat.max_self] at hh
  change 2^((z.index (z.e f.n)).e+z.r) ≤ _
  rw [hh]; exact z.single _

theorem mean {z : Index} {l r f : Items}
    (hl : z.small l) (hr : z.small r) (hf : z.small f) (hh : l.trueHits f ≤ f.n) :
    z.scale*total z.seeds (z.quote l r f) ≤ z.seeds*(512*z.bound l r f) := by
  let p := z.tileAt l r f
  have hu : z.scale*total z.seeds (p.bill l r f) ≤ z.seeds*(147*p.mass l r f) := by
    have hm := Tile.mean (z.fits_at hl hr hf hh)
    have he : p.seeds = z.seeds := z.reg _
    rw [← he]; exact hm
  unfold quote
  rw [total_add,total_const,Nat.mul_add z.scale,Nat.mul_left_comm z.scale z.seeds]
  apply Nat.le_trans (Nat.add_le_add_left hu _)
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hm : p.m ≤ z.t*z.t+2*l.n+2*r.n := Atlas.capacity hl hr
  have he : p.q.m ≤ z.t*z.t+2*f.n := capacity hf
  have h₁ := Nat.mul_le_mul_right z.t z.wide
  have h₂ := Nat.le_mul_of_pos_left (z.t*z.t) z.sp'
  have h₃ := Nat.le_mul_of_pos_left f.n (Nat.pow_pos (by decide : 0 < 2) (n := Ladder.half z.d))
  change f.n ≤ zeta z.d*f.n at h₃
  have ha := Nat.mul_le_mul_left z.scale h₁
  have hb := Nat.mul_le_mul_left z.scale he
  have hc := Nat.mul_le_mul_left z.scale h₃
  change _+147*(p.m+z.scale*(z.t*z.t+p.q.m+zeta z.d*f.n+z.t*l.trueHits r)) ≤ _
  simp only [bound,Nat.mul_add z.scale,Nat.mul_left_comm z.scale 2] at *
  omega

theorem memory {z : Index} {f : Items} (hf : z.small f) (s : Nat) :
    z.short f s*z.t ≤ 16*(2^(2*z.d)*(z.t*z.t+f.n)) := by
  let p := z.tileF f
  have ht : (p.box.listWords (p.mask f s))*z.t ≤ 2*(p.H+z.t)+(p.q.m+zeta z.d*f.n+z.t) :=
    p.tape_size f s
  have hv : zeta z.d ≤ 2^(2*z.d) := Nat.le_trans z.coins (Nat.pow_le_pow_right
    (by decide) (by omega : z.d ≤ 2*z.d))
  have he := Nat.mul_le_mul_right f.n hv
  have hh : p.q.m ≤ z.t*z.t+2*f.n := capacity hf
  have hu := Nat.mul_le_mul_left (2^(2*z.d)) hh
  have h₁ := Nat.le_mul_of_pos_left (z.t*z.t) (Nat.pow_pos (by decide : 0 < 2) (n := 2*z.d))
  have h₂ := Nat.le_mul_of_pos_left f.n (Nat.pow_pos (by decide : 0 < 2) (n := 2*z.d))
  have h₃ := Nat.le_mul_of_pos_right z.t z.tp
  rw [p.sizeH,Nat.mul_comm p.q.m] at ht
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at hu
  change (1+p.box.listWords (p.mask f s))*z.t ≤ _
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add (2^(2*z.d))]
  change _ ≤ 2*(2^(2*z.d)*p.q.m+z.t)+(p.q.m+zeta z.d*f.n+z.t) at ht
  omega

end Index

end RangeMode.Clip
