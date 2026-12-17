module

public import Sorting.Direct

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# Integer scales for the two-stage construction
-/

namespace Sorting.Direct
noncomputable section
open Tourney Stock

variable {B b x T : ℝ} {j R N p C : ℕ} {l : Layout}

theorem Range.population (h : Range x b B) (hz : 40 ≤ p) (hn : 1/b^p ≤ (N:ℝ)) :
    (10:ℝ)^40*x^8 ≤ N := by
  have he : x ≤ 100000*(1/b) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ h.pos,mul_comm]
    exact h.high
  have hp : (1000:ℝ) ≤ 1/b := by
    rw [le_div_iff₀ h.pos]
    linarith only [h.small]
  have hs := pow_le_pow_left₀ h.xp.le he 8
  rw [mul_pow] at hs
  rw [← one_div_pow] at hn
  apply le_trans _ ((pow_le_pow_right₀ (le_trans (by norm_num) hp) hz).trans hn)
  have ht := pow_le_pow_left₀ (by norm_num) hp 32
  have hb := h.pos
  have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ (1/b)^8 by positivity)
  rw [← pow_add] at hh
  linarith only [hs,hh,show (0:ℝ) ≤ (1/b)^8 by positivity]

theorem Range.capacity (h : Range (R:ℝ) b B) (hz : 40 ≤ p) (hn : 1/b^p ≤ (N:ℝ)) :
    ∃ C : ℕ, R^6 ≤ C ∧ (N:ℝ)*base ≤ 2*(128*(R:ℝ))^2*C ∧
      (128*(R:ℝ))^2*C ≤ N*base := by
  let a := N*base/(128*(R:ℝ))^2
  let C := ⌊a⌋₊
  have hp : 0 < (128*(R:ℝ))^2 := by have := h.xp;positivity
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) base_p.le
  have hl : (C:ℝ) ≤ a := Nat.floor_le (div_nonneg hn' hp.le)
  have hu : a < (C:ℝ)+1 := Nat.lt_floor_add_one a
  have hh : (R:ℝ)^6 ≤ a := by
    unfold a
    rw [le_div_iff₀ hp]
    apply le_trans _ (mul_le_mul (h.population hz hn) Fixed.base_lb (by norm_num)
      (Nat.cast_nonneg _))
    linarith only [pow_nonneg h.xp.le 8]
  have hm : R^6 ≤ C := Nat.le_floor (by rw [Nat.cast_pow];exact hh)
  have hc : (1:ℝ) ≤ C := (one_le_pow₀ (n := 6) h.one).trans (by exact_mod_cast hm)
  refine ⟨C,hm,?_,?_⟩
  · have he : (N:ℝ)*base/(128*(R:ℝ))^2 ≤ 2*C := hu.le.trans (by linarith only [hc])
    linarith only [(div_le_iff₀ hp).mp he]
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp hl

/-- The pivot parameters are not used in direct mode. -/
def spec (l : Layout) (B : ℝ) (j C : ℕ) : Spec where
  h := l
  B := B
  θ := Flex.theta
  H := 0
  J := 0
  g := 0
  m := 0
  K := 0
  top := j
  group := (size j)^5
  cap := C

theorem rules (h : Range (size j:ℝ) l.b B) (hj : 0 < j)
    (hr : l.R = size j) (hc : size j ^ 6 ≤ C) : InitialRules (spec l B j C) := by
  have hp : (l.P:ℝ) = 128*(size j:ℝ) := by rw [Layout.P,hr,Nat.cast_mul,Nat.cast_ofNat]
  have he : (spec l B j C).η = 1/(size j:ℝ)^5 := by
    change 1/(↑(size j^5):ℝ) = _
    rw [Nat.cast_pow]
  refine ⟨Nat.pow_pos (size_pos _),?_,?_,?_,?_⟩
  · change size j^5*size j ≤ C
    rwa [← pow_succ]
  · rw [he];exact h.budget le_rfl c12 le_rfl (fun _ => rfl) hj rfl l.pp hp
  · rw [he];exact h.budget c12 le_rfl c01 (by simp) hj rfl l.pp hp
  · intro _
    change 10*l.w ≤ l.b*l.T/100
    rw [Layout.w,hp,← mul_div_assoc,div_le_iff₀ (by have := h.xp;positivity)]
    linarith only [mul_le_mul_of_nonneg_left l.low (mul_pos h.pos h.xp).le,h.low]

theorem abundance (h : Range (size j:ℝ) l.b B) (hj : 0 < j)
    (hr : l.R = size j) (hq : l.Q = 128*size j) (hd : l.direct = true)
    (hz : 40 ≤ p) (hn : 1/l.b^p ≤ (N:ℝ)) :
    ∃ C, Abundant (spec l B j C) N := by
  obtain ⟨C,hc,hf,hu⟩ := h.capacity hz hn
  have hk := l.key_count
  rw [hq] at hk
  refine ⟨C,rules h hj hr hc,fun h' => by
    change l.direct = false at h';simp [hd] at h',Nat.zero_le _,?_,?_,?_⟩
  · change 2*size j ≤ N
    have hs : 2*(size j:ℝ) ≤ (N:ℝ) := by
      linarith only [h.population hz hn,
        pow_le_pow_right₀ h.one (show 1 ≤ 8 by decide),h.xp]
    exact_mod_cast hs
  · change _ ≤ 2*(l.keys.card:ℝ)*C
    rw [hk];push_cast;exact hf
  · change (l.keys.card:ℝ)*C ≤ _
    rw [hk];push_cast;exact hu

theorem supply (hB : 0 < B) (hB' : B ≤ 1) (hl : Fixed.rate ≤ B)
    (hT : 1/2100 ≤ T) (hT' : T ≤ 1/1000)
    (hz : 40 ≤ p) (hn : 1/((1/1000)*B)^p ≤ (N:ℝ)) :
    ∃ c : Spec, Abundant c N ∧ c.h.b = (1/1000)*B ∧ c.h.T = T ∧ c.B = B ∧ c.θ = Flex.theta := by
  let b := (1/1000)*B
  have hb : 0 < b := by unfold b;positivity
  have hs : b ≤ 1/1000 := mul_le_of_le_one_right (by norm_num) hB'
  obtain ⟨j,hj,hm,hu⟩ := dyadic hb hs
  have h : Range (size j:ℝ) b B :=
    ⟨hB,hB',rfl,by unfold b;rw [Fixed.rate] at hl;linarith only [hl],hm,hu⟩
  have hr : 100000 ≤ size j := by
    exact_mod_cast (le_trans (by norm_num : (100000:ℝ) ≤ 10^7) h.big)
  have hq : 100000 ≤ (↑(128*size j:ℕ):ℝ)*b := by
    push_cast
    linarith only [hm]
  let l : Layout := ⟨128*size j,size j,b,T,size_pos j,hr,Nat.le_mul_of_pos_left _ (by decide),
    hb,hs,hq,true,by simp,fun _ => le_rfl,hT,hT'⟩
  obtain ⟨C,hC⟩ := abundance (l := l) h hj rfl rfl rfl hz hn
  exact ⟨spec l B j C,hC,rfl,rfl,rfl,rfl⟩

theorem supplies (hz : 40 ≤ p) : Supplied {Flex.params with p := p} Flex.theta := by
  have he : Supplied {Flex.params with p := p} Flex.theta Fixed.rate := by
    refine (Fixed.supplies ((by decide : 6 ≤ 40).trans hz)).transfer rfl rfl
      Flex.tp.le Flex.ts Flex.tiny ?_
    change Flex.theta*Fixed.rate ≤ Fixed.theta*(1/1000)
    norm_num [Flex.theta,Fixed.rate,Fixed.theta]
  refine ⟨rfl,?_⟩
  intro N B T hb hb' _ hT hT' hn
  rcases le_total B Fixed.rate with h|h
  · exact he.2 N B T hb hb' h hT hT' hn
  · exact supply hb hb' h hT hT' hz hn

end
end Sorting.Direct
