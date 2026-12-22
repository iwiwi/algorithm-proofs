module

public import RangeMode.AgMeetCodec

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {s j x k : I → Nat}

theorem LocalShape.doubleExp (h : LocalShape e a p)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r) :
    Know e (fun i => 2^(2*j i)) := by
  have hu i : 2*j i≤(p i).t := Nat.le_trans (Nat.le_add_left ..) ((p i).bits_le (hi i))
  have hl i := Nat.le_trans (hu i) (Nat.le_trans (Nat.le_of_eq (h.teq i)) (show (a i).t≤(a i).L by have := twice_t (a i); omega))
  exact (h.room.two.mul hj (h.logWord hl)).pow
    (h.nat (fun i => Nat.pow_le_pow_right (by decide) (hl i)))

theorem Seeded.cone (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r) (hx : Know e x)
    (hk : Know e k) (hl : ∀ i, k i<(p i).m) :
    Eval e (fun i => (p i).cone (s i) (l i).token (j i) (x i) (k i)) (fun i => (a i).Z^9) := by
  apply ((h.hash u hj hi hk).raiseZ (by decide : 7≤9)).sub
  apply ((h.pos u hk hl).sub (hx.eval _)).mul ((h.doubleExp hj hi).eval _)
  apply h.square
  intro i
  rw [Nat.pow_two]
  have hd : 2*j i≤(p i).t := Nat.le_trans (Nat.le_add_left ..) ((p i).bits_le (hi i))
  exact Nat.mul_le_mul (Nat.le_trans (Nat.sub_le ..)
    (Nat.le_trans (Nat.le_of_lt (Meet.Shape.pos_lt (hl i) _ _))
      (Nat.le_trans (h.sizeP i) (ZN _)))) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hd)
        (Nat.le_trans (Nat.le_of_eq (h.zeq i)) (ZN _)))

theorem Seeded.image (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r) (hx : Know e x) :
    Eval e (fun i => (p i).image (s i) (l i).token (j i) (x i)) (fun i => (a i).Z^11) := by
  have hu : Access e (fun i => (p i).m)
      (fun i => (p i).cone (s i) (l i).token (j i) (x i)) (fun i => (a i).Z^9) :=
    ⟨fun hf hk hl => (h.pull hf).cone (u.pull hf) (hj.pull hf) (fun _ => hi _)
      (hx.pull hf) hk hl⟩
  exact (hu.maxValue h.room h.m (fun _ => Nat.pow_pos (by decide))).mono
    (fun i => LocalStep _ (h.sizeM i))

end RangeMode.AG
