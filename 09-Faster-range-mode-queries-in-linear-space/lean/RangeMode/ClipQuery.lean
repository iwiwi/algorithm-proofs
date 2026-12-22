module

public import RangeMode.ClipCap

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Tile

def query (p : Tile) (a b m v lut : Mem) (g : Vec) : Work Nat :=
  let w := p.box.stream m v lut
  let x := p.late.run (p.cables a b) w.val (fun k => g (p.keyAt a k))
  ⟨p.keyAt a x.val,256+w.time+4*x.time⟩

structure Ready (p : Tile) (l r f : Items) (s : Nat) (a b m v lut : Mem) : Prop where
  first : p.box.Ready (p.map l s) (p.mask f s) m v lut
  left : Agrees p.words a (p.write l s)
  right : Agrees p.words b (p.write r s)
  fits : l.fits p.toShape

variable {p : Tile} {l r f : Items} {s : Nat} {a b m v lut : Mem}

theorem Ready.score (h : p.Ready l r f s a b m v lut) (g : Vec) {k : Nat}
    (hk : k < l.n) (he : r.has (l.token k)) (hf : f.has (l.token k)) :
    g (l.key k) ≤ g (p.query a b m v lut g).val := by
  have ht := wire (p := p) h.left h.right f
  have hn := Nat.lt_of_lt_of_le hk h.fits.1
  have hp := Shape.pos_lt hn s l.token
  have hy := p.late.exec_ok ht h.first.fits (Nat.le_refl _)
  have hu := (Sift.winner_ok ht.last hy (fun k => g (p.keyAt a k))).2
  rw [p.late.span _ (Nat.le_refl _)] at hu
  have hs := hu _ hp (keeps h.fits hk he hf)
  have h₀ : p.keyAt a (p.pos s l.token k) = l.key k := by
    rw [Shape.keyAt,Shape.tailAt,left_part (right_part (right_part h.left)) _ hp,
      Int.toNat_natCast,Items.inv_eq s hn]
  rw [h₀] at hs; exact hs

def baseCost (p : Tile) (f : Items) (s : Nat) :=
  (1+p.steps+p.n p.d+p.box.count (p.mask f s))*p.t
def bill (p : Tile) (l r f : Items) (s : Nat) :=
  p.baseCost f s + total (p.steps+1) (p.price l r f s) + p.t*l.hits r p.toShape s p.r

theorem Ready.cost (h : p.Ready l r f s a b m v lut) (g : Vec) :
    p.t*(p.query a b m v lut g).time ≤ 16384*p.bill l r f s := by
  let x := p.cables a b
  let w := (p.box.stream m v lut).val
  let g' := fun k => g (p.keyAt a k)
  let live := p.late.liveWords x w
  let ex := p.late.exec x w p.steps
  let y := Sift.winner (p.shape (p.d+p.steps)) x.last ex.val (p.n (p.d+p.steps)) g'
  have hr := wire (p := p) h.left h.right f
  have ht : ex.time ≤ 16+384*p.steps+256*total p.steps live :=
    p.late.exec_time x w (Nat.le_refl _)
  have hlive : p.t*total (p.steps+1) live ≤ total (p.steps+1) (p.price l r f s) := by
    rw [← total_scale]
    exact total_le (fun _ hi => step_cost hr h.first.fits h.fits (Nat.le_of_lt_succ hi))
  have hw := (Sift.winner_ok hr.last (p.late.exec_ok hr h.first.fits (Nat.le_refl _)) g').1
  rw [p.late.span _ (Nat.le_refl _)] at hw
  change y.time = 128*live p.steps+4+2176*weight p.P ((p.test l r f s).keep p.steps) at hw
  have hf := final (s := s) (r := r) (f := f) h.fits
  have hu : (p.box.stream m v lut).time ≤ 64+384*p.n p.d+
      128*p.box.count (p.mask f s)+16*live 0 := h.first.time
  have hh : live 0 ≤ total (p.steps+1) live := by
    have h₀ (n : Nat) : live 0 ≤ total (n+1) live := by
      induction n with
      | zero => simp [total]
      | succ i ih => exact Nat.le_trans ih (Nat.le_add_right ..)
    exact h₀ _
  let c := 1+p.steps+p.n p.d+p.box.count (p.mask f s)
  have hv : (p.query a b m v lut g).time ≤ 2048*c +
      2048*total (p.steps+1) live + 8704*l.hits r p.toShape s p.r := by
    change 256+(p.box.stream m v lut).time+4*(64+ex.time+y.time) ≤ _
    rw [total] at hh ⊢; unfold c; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ hv)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p.t 2048,Nat.mul_left_comm p.t 2048,
    Nat.mul_left_comm p.t 8704,Nat.mul_comm p.t c,bill,baseCost]
  unfold c; omega

end Tile

end RangeMode.Clip
