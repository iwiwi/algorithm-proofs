module

public import Coord.Constants
public import Coord.LocalTests

/-! # Local inequalities with variable prices -/
@[expose] public section
namespace Coordinated
open SplineCore SplinePotential Cells Cells.Local Simple

def Joint (p q r : Rat) : Prop := p*q ≤ r ∧ r ≤ p ∧ r ≤ q

namespace Estimates

theorem shared_pair {p r : Rat} (hp : unit p) (hr : Joint s p r) :
    let w := 700/1000*r+300/1000*(s*(p-r)/(1-s))
    let v := p+525/1000*(s-r)
    2*V+h p ≤ p-2*w+h w+h v+T.price := by
  have h0 := shared_valid s p r Rat.le_refl Rat.le_refl hp.1 hp.2 hr.1 hr.2.1 hr.2.2
  rw [zero_price,pool_price] at h0
  simp only [shared,Form.val,s,price,V] at h0 ⊢
  grind

theorem conditional_pair {p : Rat} (hp : unit p) :
    let w := 580/1000*p
    let v := p+267/1000*(1-p)
    2*V+h p ≤ p-2*w+h w+h v+Dp (condBias p) := by
  have h0 := arrival_valid 0 p 0 Rat.le_refl Rat.le_refl hp.1 hp.2 (by grind) Rat.le_refl hp.1
  rw [zero_price] at h0
  have he := birth_X hp
  simp only [arrival,Form.val,condBias,Dp,V] at h0 ⊢
  grind

theorem simple_pool (j : Simple) (hne : j ≠ T) {q r : Rat} (hq : unit q) (hr : Joint j.bias q r) :
    let p := j.bias
    let w := r+j.high*(q-r)
    let v := p+q-r+j.low*(r/p-q)
    j.price+h q ≤ (j.deg+1)*v+(j.deg-1)*w-j.deg*q+h w+h v := by
  cases j with
  | T => contradiction
  | H =>
    have h0 := poolH_valid H.bias q r Rat.le_refl Rat.le_refl hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    rw [zero_price,pool_price] at h0
    simp only [poolH,Form.val,bias,g,low,high,price,deg] at h0 ⊢
    grind
  | R =>
    have h0 := poolR_valid R.bias q r Rat.le_refl Rat.le_refl hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    rw [zero_price,pool_price] at h0
    simp only [poolR,Form.val,bias,s,low,high,price,deg] at h0 ⊢
    grind
  | C =>
    have h0 := poolC_valid C.bias q r Rat.le_refl Rat.le_refl hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    rw [zero_price,pool_price] at h0
    simp only [poolC,Form.val,bias,s,low,high,price,deg] at h0 ⊢
    grind
  | K =>
    have h0 := poolK_valid K.bias q r Rat.le_refl Rat.le_refl hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    rw [zero_price,pool_price] at h0
    simp only [poolK,Form.val,bias,low,high,price,deg] at h0 ⊢
    grind

theorem unguarded_pool {p q r : Rat} (hp : unit p) (hq : unit q) (hr : Joint p q r) :
    let w := r+41630/100000*(q-r)
    let v := p+q-r+27496/100000*(1-p-q+r)
    G p+h q ≤ 2*v-q+h w+h v := by
  have h0 := poolA_valid p q r hp.1 hp.2 hq.1 hq.2 hr.1 hr.2.1 hr.2.2
  rw [pool_price] at h0
  simp only [poolA,Form.val,G] at h0 ⊢; grind

theorem promoted_pool {p q r : Rat} (hs : s ≤ p) (hp : p ≤ 1) (hq : unit q) (hr : Joint p q r) :
    let w := r+12351/100000*(q-r)
    let v := p+q-r+3984/100000*(1-p-q+r)
    Q p+h q ≤ 3*v+w-2*q+h w+h v := by
  have h0 := poolW_valid p q r hs hp hq.1 hq.2 hr.1 hr.2.1 hr.2.2
  rw [pool_price] at h0
  simp only [poolW,Form.val,Q] at h0 ⊢; grind

theorem X_pool {p q r δ : Rat} (hp : 45/100 ≤ p) (hp' : p ≤ 58/100)
    (hq : unit q) (hr : Joint p q r) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 13/400) :
    let w := r+410/1000*(q-r)
    let v := p+q-r+520/1000*(r-p*q-δ)
    Dp p+h q ≤ 2*v-q+h w+h v := by
  intro w v
  let a := p+q-r+520/1000*(r-p*q)
  let b := p+q-r+520/1000*(r-p*q-13/400)
  have ca : Dp p+h q ≤ 2*a-q+h w+h a := by
    have h0 := conditional0_valid p q r (by grind) (by grind) hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    rw [pool_price] at h0
    simp only [conditional0,Form.val,Dp,w,a] at h0 ⊢; grind
  have cb : Dp p+h q ≤ 2*b-q+h w+h b := by
    have h0 := conditional1_valid p q r (by grind) (by grind) hq.1 hq.2 hr.1 hr.2.1 hr.2.2
    rw [pool_price] at h0
    simp only [conditional1,Form.val,Dp,w,b] at h0 ⊢; grind
  have prod := rat_mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ 1-q by have := hq.2; grind)
  have hb : 0 ≤ b := by have := hr.1; have := hr.2.2; unfold b; grind
  have ha : a ≤ 1 := by have := hr.1; unfold a; grind
  have hv : b ≤ v ∧ v ≤ a := by dsimp only [a,v,b]; constructor <;> grind
  obtain ⟨t,ht,he⟩ := mix_repr hv.1 hv.2
  have hc := h_concave hb (by grind) (by grind) ha ht.1 ht.2
  unfold mix at he
  rw [he] at hc
  have hm := mix_mono ht cb ca
  rw [mix_same] at hm; unfold mix at hm; grind

theorem alone_A {p : Rat} (hp : unit p) :
    let v := p+57164/100000*(1-p)
    G p + 593/1000 ≤ 2*v + h v := by
  have h0 := aloneA_valid p 0 0 hp.1 hp.2 Rat.le_refl Rat.le_refl (by grind) hp.1 Rat.le_refl
  rw [zero_price] at h0
  simp only [aloneA,Form.val,G] at h0 ⊢
  have := h_zero
  grind

theorem alone_W {p : Rat} (hs : s ≤ p) (hp : p ≤ 1) :
    let v := p+(1/2)*(1-p)
    Q p + 593/1000 ≤ 3*v + h v := by
  have h0 := aloneW_valid p 0 0 hs hp Rat.le_refl Rat.le_refl (by grind) (by unfold s at hs; grind) Rat.le_refl
  rw [zero_price] at h0
  simp only [aloneW,Form.val,Q] at h0 ⊢
  have := h_zero
  grind

theorem solo (j : Role) (f : Bool) {p : Rat} (hp : unit p) (hn : j ≠ .X)
    (hs : j = .W → s ≤ p) :
    j.credit p + (if f then 593/1000 else 51/100) ≤
      (j.deg+1)*j.assigned f p + h (j.assigned f p) := by
  cases j with
  | X => contradiction
  | simple i =>
    have he : (Role.simple i).assigned f p = i.target f := by
      change i.bias+i.a f*(1-i.bias)=i.target f
      have := i.params f; grind
    rw [he]; exact solo_simple i f
  | A =>
    have := alone_A hp
    simp only [Role.credit,Role.deg,Role.assigned,Role.prob,Role.aug]
    cases f <;> grind
  | W =>
    have := alone_W (hs rfl) hp.2
    simp only [Role.credit,Role.deg,Role.assigned,Role.prob,Role.aug,Rat.max_def,hs rfl,↓reduceIte]
    cases f <;> grind

theorem W_one {p : Rat} (hs : s ≤ p) (hp : p ≤ 1) :
    let v := s+(1-s)*p
    Q p+H.price ≤ 3*v+h s+h v := by
  have h0 := settleH_valid p 0 0 hs hp Rat.le_refl Rat.le_refl (by grind) (by unfold s at hs; grind) Rat.le_refl
  rw [zero_price] at h0
  simp only [settleH,Form.val,s,Q,price] at h0 ⊢; grind

theorem W_two {p : Rat} (hs : s ≤ p) (hp : p ≤ 1) :
    let v := 3/5+(1-3/5)*p
    Q p+C.price ≤ 3*v+3/5+h (3/5)+h v := by
  have h0 := settleC_valid p 0 0 hs hp Rat.le_refl Rat.le_refl (by grind) (by unfold s at hs; grind) Rat.le_refl
  rw [zero_price] at h0
  simp only [settleC,Form.val,Q,price] at h0 ⊢; grind

theorem KK {p : Rat} (ha : 9/16 ≤ p) (hb : p ≤ 3/4) :
    let w := max (742/1000) p
    let v := max (898/1000) (3/2-p)
    2*K.price ≤ 4*v+2*w+h w+h v := by
  have hp : 0 ≤ p := by grind
  rw [Rat.max_def,Rat.max_def]
  by_cases he : p ≤ 301/500
  · have h0 := equalK0_valid p 0 0 ha he Rat.le_refl Rat.le_refl (by grind) hp Rat.le_refl
    simp only [equalK0,Form.val,zero_price,price] at h0 ⊢; grind
  by_cases he' : p ≤ 371/500
  · have h0 := equalK1_valid p 0 0 (by grind) he' Rat.le_refl Rat.le_refl (by grind) hp Rat.le_refl
    simp only [equalK1,Form.val,zero_price,price] at h0 ⊢; grind
  · have h0 := equalK2_valid p 0 0 (by grind) hb Rat.le_refl Rat.le_refl (by grind) hp Rat.le_refl
    simp only [equalK2,Form.val,zero_price,price] at h0 ⊢; grind

end Estimates
end Coordinated
