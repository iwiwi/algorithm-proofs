module

public import Sorting.Capacity

@[expose] public section

/-!
# All parameters on one common dyadic scale
-/

namespace Sorting.Fixed
noncomputable section
open Stock Tourney

variable {D d C N : ℕ} {B b T : ℝ} {l : Layout}

def build (l : Layout) (B : ℝ) (D d C : ℕ) : Spec where
  h := l
  B := B
  θ := theta
  H := D^12
  J := D^11
  g := D
  m := D^11
  K := D^2
  top := 3*d
  group := D^26
  cap := C

theorem size_top (he : D = 2^d) : size (3*d) = D^3 := by
  rw [size,mul_comm,pow_mul,he]

theorem size_eight (he : D = 2^d) : size (8*(3*d)) = D^24 := by
  rw [size,← mul_assoc,show 8*3 = (24:ℕ) by decide,mul_comm,pow_mul,he]

theorem depth_bound (hd : 80 ≤ d) : (3*d+1)*10^20 ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ' 2 d]
    apply (Nat.mul_le_mul_right (10^20) (show 3*(d+1)+1 ≤ 2*(3*d+1) by omega)).trans
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ ih

theorem rules (h : Region (D:ℝ) l.b B) (he : D = 2^d) (hd : 0 < d)
    (hq : l.Q = 100000*D^13) (hr : l.R = 2^76*D^12) (hc : D^37 ≤ C) (hs : l.direct = false) :
    LocalRules (build l B D d C) := by
  have hp : 0 < D := Nat.cast_pos.mp h.pos
  have ht : 0 < 3*d := by omega
  have ht' : (↑(3*d):ℝ)+1 ≤ (D:ℝ)/10^20 := by
    have hh : 80 ≤ d := by
      by_contra! hf
      have hi : D < 10^27 := by
        rw [he]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) hf.le).trans_lt (by decide)
      exact (not_lt_of_ge h.big) (by exact_mod_cast hi)
    rw [le_div_iff₀ (by norm_num),he]
    exact_mod_cast depth_bound hh
  have ht₁ : (size (3*d):ℝ) = (D:ℝ)^3 := by rw [size_top he,Nat.cast_pow]
  have ht₂ : (size (8*(3*d)):ℝ) = (D:ℝ)^24 := by rw [size_eight he,Nat.cast_pow]
  have hR : (l.R:ℝ) = 2^76*(D:ℝ)^12 := by
    rw [hr,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow]
  have hL : (l.L:ℝ) = 20*(100000*(D:ℝ)^13) := by
    rw [Layout.L,hq];push_cast;rfl
  have hP : (l.P:ℝ) ≤ 10^25*(D:ℝ)^12 := by
    rw [Layout.P,Nat.cast_mul,Nat.cast_ofNat,hR]
    linarith only [pow_nonneg h.pos.le 12]
  have hH : (↑(D^12):ℝ) ≤ 10^25*(D:ℝ)^12 := by
    rw [Nat.cast_pow]
    exact le_mul_of_one_le_left (pow_nonneg h.pos.le _) (by norm_num)
  have hg : (build l B D d C).η = 1/(D:ℝ)^26 := by
    change 1/(↑(D^26):ℝ) = _
    rw [Nat.cast_pow]
  refine ⟨hs,Nat.pow_pos hp,Nat.pow_pos hp,?_,?_,h.rule_big,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change D^26*D^11 ≤ C
    rw [← pow_add];exact hc
  · change D^26*size (3*d) ≤ C
    rw [size_top he,← pow_add]
    exact (Nat.pow_le_pow_right hp (by decide)).trans hc
  · change 1000*(D:ℝ)^6 ≤ l.R
    rw [hR];exact h.sufficient_length
  · exact ⟨h.rule_scale,Nat.cast_pow D 12,Nat.cast_pow D 11⟩
  · exact ⟨76+d*12,by change l.R = _;rw [hr,he,pow_add,pow_mul]⟩
  · exact ⟨d*2,by change D^2 = _;rw [he,pow_mul]⟩
  · change 4*(l.L:ℝ) ≤ (l.R:ℝ)*(↑(D^2):ℝ)
    rw [hL,hR,Nat.cast_pow];exact h.gran
  · rw [hg];exact h.budget le_rfl c12 le_rfl ht ht' ht₁ ht₂ l.pp hP
  · rw [hg];exact h.budget le_rfl c12 le_rfl ht ht' ht₁ ht₂ (Nat.pow_pos hp) hH
  · rw [hg];exact h.budget c12 le_rfl c01 ht ht' ht₁ ht₂ l.pp hP
  · intro dir
    exact h.star dir hR (Nat.cast_pow D 2) (Nat.cast_pow D 11)
      ((build l B D d C).νq dir) ((build l B D d C).q_max dir)
  · intro dir
    rw [hg]
    change 1/(D:ℝ)^26+8/(D:ℝ)/l.R ≤ _
    rw [hR];exact h.close dir
  · intro dir
    change _ ≤ 1/(l.L:ℝ)
    rw [hL];exact h.fine dir

end
end Sorting.Fixed
