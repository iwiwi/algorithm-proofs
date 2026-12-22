module

public import RangeMode.ClipMasks

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Kit

abbrev close (p : Kit) (S T F : Mask) (x y : Vec) (s : Nat) :=
  p.cost S T F x y s ≤ 262144*(p.B*p.t)

theorem run_ok {p : Kit} {a b v : Mem} {S T F : Mask} {x y : Vec} {s : Nat}
    (hl : p.many S) (hr : p.many T) (hf : p.few F) (hs : s < p.seeds)
    (ha : Agrees p.big a (p.first S x)) (hb : Agrees p.big b (p.first T y))
    (hv : Agrees p.smallCap v (p.third F x s))
    (he : p.close S T F x y s) (g : Vec) :
    let ans := p.run a b v s g
    ans.time ≤ 4300000000*p.B ∧
      ∀ k < p.span, F k → p.shared S T x y k → g k ≤ g ans.val := by
  have hd : p.Data (p.bins S x) (p.bins T y) (p.bins F x) s a b v := ⟨ha,hb,hv,hs⟩
  obtain ⟨ht,hu⟩ := works (tests hl hr hf x y) hd g
  constructor
  · have hh : 128+2048*p.groups ≤ 2176*p.B := by
      have := p.count_le; have := p.bp; omega
    apply Nat.le_of_mul_le_mul_left _ p.tp
    apply Nat.le_trans ht
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hh)
      (Nat.mul_le_mul_left 16384 he))
    rw [Nat.mul_left_comm p.t 2176,Nat.mul_left_comm p.t 4300000000,Nat.mul_comm p.B p.t]
    omega
  · intro k hk hfk he'
    obtain ⟨i,hi,j,hj,ho,hy⟩ := Bundle.hit hk he'
    have hh := hu i hi j hj hy (present hj (by rw [ho]; exact hfk))
    rwa [ho] at hh

theorem often {p : Kit} {S T F : Mask} {x y : Vec}
    (hl : p.many S) (hr : p.many T) (hf : p.few F)
    (hh : weight p.span (p.shared S T x y) ≤ 8*p.B) :
    2*weight p.seeds (fun s => decide (¬p.close S T F x y s)) ≤ p.seeds := by
  have ht := average hl hr hf x y
  have he : 512*(146*(p.B*p.t)+p.t*weight p.span (p.shared S T x y)) ≤
      131072*(p.B*p.t) := by
    have hv := Nat.mul_le_mul_left p.t hh
    rw [Nat.mul_left_comm p.t 8,Nat.mul_comm p.t p.B] at hv; omega
  have hv := Nat.le_trans ht (Nat.mul_le_mul_left _ he)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 131072)
    (Nat.mul_pos p.bp p.tp))
  apply Nat.le_trans _ hv
  rw [Nat.mul_comm 2,Nat.mul_assoc,← Nat.mul_assoc 2 131072,Nat.mul_comm,
    weight,← total_scale]
  apply total_le; intro s _
  simp only [bit,decide_eq_true_eq,close]
  split
  · rw [Nat.mul_one]; omega
  rw [Nat.mul_zero]; exact Nat.zero_le _

end Kit

end RangeMode.Clip
