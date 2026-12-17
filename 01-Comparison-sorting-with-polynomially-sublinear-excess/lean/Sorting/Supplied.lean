module

public import Sorting.Build

@[expose] public section

/-!
# Unconditional production and the sorting theorem
-/

namespace Sorting
noncomputable section
open Stock

namespace Fixed
variable {D d N : ℕ} {B : ℝ} {l : Layout}

theorem abundance {p : ℕ} (hz : 6 ≤ p) (h : Region (D:ℝ) l.b B) (he : D = 2^d) (hd : 0 < d)
    (hq : l.Q = 100000*D^13) (hr : l.R = 2^76*D^12) (hn : 1/l.b^p ≤ (N:ℝ)) (hs : l.direct = false) :
    ∃ C, Abundant (build l B D d C) N := by
  obtain ⟨C,hm,h₁,h₂⟩ := h.capacity hz hn
  have hk : l.keys.card = (100000*D^13)^2 := by rw [l.key_count,hq]
  have hrule := rules h he hd hq hr hm hs
  refine ⟨C,hrule.initial,fun _ => hrule,?_,?_,?_,?_⟩
  · change D^12 ≤ l.keys.card
    rw [hk,mul_pow,← pow_mul]
    exact (Nat.pow_le_pow_right (Nat.cast_pos.mp h.pos) (show 12 ≤ 13*2 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  · change 2*Tourney.size (3*d) ≤ N
    rw [size_top he];exact h.top_small hz hn
  · change _ ≤ 2*(l.keys.card:ℝ)*C
    rw [hk];push_cast;exact h₁
  · change (l.keys.card:ℝ)*C ≤ _
    rw [hk];push_cast;exact h₂

theorem supplies {p : ℕ} (hz : 6 ≤ p) : Supplied {params with p := p} theta := by
  refine ⟨rfl,?_⟩
  intro N B T hB hB' _ hT hT' hn
  let b := rate*B
  have hb : 0 < b := mul_pos rp hB
  have hs : b ≤ 1/1000 := (mul_le_of_le_one_right rp.le hB').trans rs
  obtain ⟨d,hd,hl,hu⟩ := dyadic hb (hs.trans (by norm_num))
  let D : ℕ := 2^d
  have hp : 0 < D := Nat.two_pow_pos d
  have h : Region (D:ℝ) b B := ⟨Nat.cast_pos.mpr hp,hB,hB',rfl,hl,hu⟩
  have hq : 100000 ≤ (↑(100000*D^13:ℕ):ℝ)*b := by
    push_cast
    linarith only [h.low]
  have hr : b*(↑(2^76*D^12:ℕ):ℝ) ≤ 1 := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow];exact h.coarse
  have hr' : 100000 ≤ 2^76*D^12 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    exact le_trans (by norm_num) h.r_big
  have hp' : 0 < 2^76*D^12 := Nat.mul_pos (by decide) (Nat.pow_pos hp)
  have ho : 2^76*D^12 ≤ 100000*D^13 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [h.gap (i := 12) (j := 13) (by decide),pow_nonneg h.pos.le 12]
  let l : Layout := ⟨100000*D^13,2^76*D^12,b,T,hp',hr',ho,hb,hs,hq,false,fun _ => hr,by simp,hT,hT'⟩
  obtain ⟨C,hC⟩ := abundance (l := l) hz h rfl hd rfl rfl hn rfl
  exact ⟨build l B D d C,hC,rfl,rfl,rfl,rfl⟩

end Fixed

end
end Sorting
