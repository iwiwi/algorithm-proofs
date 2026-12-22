module

public import RangeMode.ClipLate

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Tile

def limit (p : Tile) (l r f : Items) (s : Nat) : Nat → Nat
  | 0 => l.hits f p.q s p.d
  | i+1 => l.hits r p.toShape s (p.d+i)
def price (p : Tile) (l r f : Items) (s i : Nat) :=
  3*p.n (p.d+i)*p.t+zeta (p.d+i)*p.limit l r f s i

theorem cap {p : Tile} {l r f : Items} {s i : Nat}
    (hl : l.fits p.toShape) (hi : i ≤ p.steps) :
    weight p.P ((p.test l r f s).keep i) ≤ p.limit l r f s i := by
  have hm {u : Nat} (h : (p.test l r f s).keep i u) :
      l.inv p.toShape s u < l.n ∧ p.pos s l.token (l.inv p.toShape s u) = u := by
    have hh := active h
    simpa [Items.live] using hh
  have inj (u : Nat) (_ : u < p.P) (v : Nat) (_ : v < p.P)
      (hu : (p.test l r f s).keep i u) (hv : (p.test l r f s).keep i v)
      (he : l.inv p.toShape s u = l.inv p.toShape s v) : u=v := by
    have h := (hm hu).2
    rw [he,(hm hv).2] at h; exact h.symm
  cases i with
  | zero =>
    apply Meet.count_image (l.inv p.toShape s) _ inj
    intro u _ hh
    obtain ⟨ha,hb⟩ := hm hh
    refine ⟨ha,?_⟩
    change f.find p.q s p.d (p.q.val s l.token p.d (l.inv p.toShape s u))
    rw [← projection l s (Nat.lt_of_lt_of_le ha hl.1),hb]
    exact (Bool.and_eq_true_iff.mp hh).2
  | succ i =>
    apply Meet.count_image (l.inv p.toShape s) _ inj
    intro u _ hh
    obtain ⟨ha,hb⟩ := hm hh
    refine ⟨ha,?_⟩
    have he := Sift.Inputs.last hh
    change 1 = bit (r.find p.toShape s (p.d+i) (p.image s l.token (p.d+i) u)) at he
    change r.find p.toShape s (p.d+i) (p.val s l.token (p.d+i) (l.inv p.toShape s u))
    rw [← Shape.image_ok s _ (Nat.le_of_lt_succ (earlier hi)) (Nat.lt_of_lt_of_le ha hl.1),hb]
    exact Classical.byContradiction (fun h => by simp [bit,h] at he)

theorem final {p : Tile} {l r f : Items} {s : Nat}
    (hl : l.fits p.toShape) :
    weight p.P ((p.test l r f s).keep p.steps) ≤ l.hits r p.toShape s p.r := by
  have h := cap (s := s) (r := r) (f := f) hl (Nat.le_refl _)
  have hh : p.steps = (p.r-p.d)+1 := by
    have := p.start; unfold steps Shape.depth; omega
  rw [hh,limit,Nat.add_sub_of_le p.start] at h
  rwa [hh]

theorem step_cost {p : Tile} {l r f : Items} {s i : Nat} {a b : Mem} {w : Sift.Stream}
    (hm : p.late.Ready (p.cables a b) (p.test l r f s))
    (hw : Sift.Fits p.box.p p.box.n (p.initial l f s) w)
    (hl : l.fits p.toShape) (hi : i ≤ p.steps) :
    p.t * p.late.liveWords (p.cables a b) w i ≤ p.price l r f s i := by
  have h := Sift.size_bound (p.late.exec_ok hm hw hi)
  rw [p.late.span _ hi] at h
  change p.late.liveWords _ _ _ * p.a (p.d+i) ≤ 3*p.n (p.d+i)*p.a (p.d+i) + weight p.P _ at h
  have hh := Nat.mul_le_mul_right (zeta (p.d+i))
    (Nat.le_trans h (Nat.add_le_add_left (cap hl hi) _))
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,p.lanes (valid hi),Nat.mul_comm _ (zeta _)] at hh
  rw [Nat.mul_comm]; exact hh

end Tile

end RangeMode.Clip
