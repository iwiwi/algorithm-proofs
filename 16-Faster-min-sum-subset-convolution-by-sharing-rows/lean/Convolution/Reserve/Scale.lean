module

public import Convolution.Reserve.Ranks

@[expose] public section
set_option autoImplicit false

/-! Exact bounds for any integral number of copies of a pattern. -/

namespace MSSC.Reserve

theorem upgrade {num den u v r b : Nat} (h : v*den^r ≤ num^r)
    (hp : 0 < den) (hb : u*num < b*den) :
    u^r*v ≤ b^r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < den^r from Nat.pow_pos hp)
  rw [Nat.mul_assoc,← Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_lt hb) _

theorem prefix_bound (a b r : Nat) :
    binom ((a+b+a)*r) (b*r)*2^((a+b+a)*r-b*r)*(a^a*b^b*a^a)^r ≤
      ((a+b+a)^(a+b+a))^r := by
  have h := bin_top b (a+a) r
  rw [show b+(a+a)=a+b+a by omega,show (a+a)^(a+a) = 2^(a+a)*(a^a*a^a) by
    rw [← Nat.two_mul,Nat.mul_pow,Nat.two_mul,Nat.pow_add a]] at h
  rw [show (a+b+a)*r-b*r=(a+a)*r by rw [Nat.add_mul,Nat.add_mul,Nat.add_mul];omega,
    Nat.pow_mul, Nat.mul_assoc,← Nat.mul_pow]
  rw [show 2^(a+a)*(a^a*b^b*a^a) = b^b*(2^(a+a)*(a^a*a^a)) by ac_rfl]
  exact h

namespace Data
variable (w : Data) (r : Nat)

def pre := binom (w.m*r) (w.b*r)*2^(w.m*r-w.b*r)
def post := binom (w.d*r) (w.k*r)*binom (w.k*r) (w.x*r)
def s := (w.saving^r).log2
def budget := 2*w.fee^r
def load (v : Factors) := 2^(w.m*r)*v.weight (w.a*r) (w.b*r) (w.a*r)

theorem pre_top : w.pre r * w.preDen^r ≤ w.preNum^r :=
  prefix_bound w.a w.b r

theorem post_ways : w.post r = ways (w.x*r) (w.x*r) (w.z*r) := by
  rw [ways,← Nat.add_mul,← Nat.add_mul]
  rfl

theorem post_top : w.post r * w.postDen^r ≤ w.postNum^r := by
  rw [post_ways]
  exact tri_top w.x w.x w.z r

theorem loaded (v : Factors) : (2^w.m*w.wt v)^r = w.load r v := by
  simp only [load,wt,Factors.weight,Nat.mul_pow,← Nat.pow_mul]

theorem base : w.fee^r ≤ w.budget r := Nat.le_mul_of_pos_left _ (by decide)

theorem upper : w.fee^r*w.saving^r ≤ w.budget r*2^(w.s r) := by
  have h : w.saving^r ≤ 2^(w.s r+1) := Nat.le_of_lt Nat.lt_log2_self
  rw [Nat.pow_succ] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by unfold budget; ac_rfl))

end Data

namespace Pattern
variable (p : Pattern) (r : Nat)

theorem base_front :
    let w := p.data
    front (w.m*r) (w.d*r) ≤ w.budget r := by
  intro w
  apply Nat.le_trans _ (w.base _)
  rw [front,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_lt p.front_check.1) _

theorem base_fixed :
    let w := p.data
    2^(w.m*r)*2^(w.d*r)*2^(w.k*r)*2^(w.k*r) ≤ w.budget r := by
  intro w
  apply Nat.le_trans _ (w.base _)
  simp only [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_lt p.front_check.2) _

theorem cell_fixed :
    let w := p.data
    2^(w.m*r)*(binom (w.d*r) (w.k*r)*2^(w.k*r))*2^(w.k*r) ≤ w.budget r := by
  intro w
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (binom_le ..)))) (p.base_fixed r)

theorem base_low :
    let w := p.data
    2^(w.m*r)*2^(w.d*r)*2^(w.k*r) ≤ w.budget r := by
  intro w
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (p.base_fixed r)

theorem save_le : 2^(p.data.s r) ≤ p.data.saving^r :=
  Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos p.saving_pos))

theorem base_dense :
    let w := p.data
    w.pre r * 2^(w.d*r) * 2^(w.s r) ≤ w.budget r := by
  intro w
  apply Nat.le_trans (Nat.mul_le_mul_left _ (p.save_le r))
  apply Nat.le_trans _ (w.base r)
  rw [Nat.mul_assoc,Nat.mul_comm (w.pre r),Nat.pow_mul,← Nat.mul_pow]
  exact upgrade (w.pre_top r) p.pre_pos p.dense_check

theorem leader_cap :
    let w := p.data
    w.pre r * 2^(w.k*r) ≤ w.price^r := by
  intro w
  rw [Nat.mul_comm,Nat.pow_mul]
  exact upgrade (w.pre_top r) p.pre_pos p.stock_check.1

theorem stock_cap {h : Nat}
    (hpos : 0 < h) (e : h < p.data.d)
    (hb : p.data.preNum * p.data.postNum <
      p.data.price * (p.data.preDen * (h^h*(p.data.d-h)^(p.data.d-h)))) :
    let w := p.data
    w.pre r * binom (w.d*r) (h*r) ≤ w.price^r := by
  intro w
  have he : h ≤ w.d := Nat.le_of_lt e
  have ht := bin_top h (w.d-h) r
  rw [Nat.add_sub_of_le he] at ht
  have h₁ := Nat.mul_le_mul (w.pre_top r) ht
  have h₂ : 0 < w.d-h := Nat.sub_pos_of_lt e
  rw [← Nat.one_mul (w.pre r * _),← Nat.one_pow r]
  refine upgrade (num := w.preNum*w.postNum) (den := w.preDen * (h^h*(w.d-h)^(w.d-h)))
    (u := 1) (v := w.pre r * binom (w.d*r) (h*r)) ?_
    (Nat.mul_pos p.pre_pos (Nat.mul_pos (Nat.pow_pos hpos) (Nat.pow_pos h₂))) ?_
  · rw [Nat.mul_pow w.preDen, Nat.mul_pow w.preNum]
    apply Nat.le_trans _ h₁
    exact Nat.le_of_eq (by ac_rfl)
  · simpa using hb

theorem level_cap :
    let w := p.data
    w.pre r * binom (w.d*r) (w.k*r) ≤ w.price^r := by
  have hx := p.pos.2.2.1
  have hz := p.pos.2.2.2.1
  apply p.stock_cap r (h := p.data.k) (by unfold Data.k; omega) (by unfold Data.d; omega)
  rw [show p.data.d-p.data.k=p.data.z from Nat.add_sub_cancel_left ..]
  exact p.stock_check.2.1

theorem right_cap :
    let w := p.data
    w.pre r * binom (w.d*r) (w.x*r) ≤ w.price^r := by
  apply p.stock_cap r (h := p.data.x) p.pos.2.2.1
    (by have := p.pos.2.2.1; unfold Data.d Data.k; omega)
  rw [show p.data.d-p.data.x=p.data.x+p.data.z by unfold Data.d Data.k; omega]
  exact p.stock_check.2.2

theorem base_right :
    let w := p.data
    5^(w.m*r)*2^(w.d*r)*binom (w.k*r) (w.x*r) ≤ w.budget r*2^(w.s r)*2^(w.m*r) := by
  intro w
  apply Nat.le_trans (Nat.mul_le_mul_left _ (binom_le ..))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (w.upper _))
  simp only [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_lt p.right_check) _

theorem base_left :
    let w := p.data
    let v := w.bias.leftFactors
    v.gross^(w.m*r)*w.post r*binom (w.k*r) (w.x*r) ≤ w.budget r*2^(w.s r)*w.load r v := by
  intro w v
  have h : v.gross^w.m*2^w.k*w.postNum < w.fee*w.saving*(2^w.m*w.wt v)*w.postDen :=
    by rw [Nat.mul_right_comm]; exact p.left_check
  apply Nat.le_trans (Nat.mul_le_mul_left _ (binom_le ..))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (w.upper _))
  rw [Nat.mul_right_comm _ (w.post r),Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,
    ← w.loaded,← Nat.mul_pow,← Nat.mul_pow]
  exact upgrade (w.post_top _) p.post_pos h

theorem base_phase :
    let w := p.data
    let v := w.bias.moveFactors
    v.gross^(w.m*r)*w.post r ≤ w.budget r*2^(w.s r)*w.load r v := by
  intro w v
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (w.upper _))
  rw [Nat.pow_mul,← w.loaded,← Nat.mul_pow,← Nat.mul_pow]
  exact upgrade (w.post_top _) p.post_pos p.phase_check

def plan : SplitPlan :=
  let w := p.data
  ⟨w.width*r,w.m*r,w.d*r,w.k*r,w.a*r,w.b*r,w.a*r,w.x*r,w.x*r,w.z*r,w.s r,
   w.budget r,w.multiplier^r,w.bias,(Nat.add_mul _ _ _).symm,by rw [← Nat.add_mul,← Nat.add_mul];rfl,
   (Nat.add_mul _ _ _).symm,(Nat.add_mul _ _ _).symm,p.left_pos,p.move_pos,p.base_front r,
   p.base_low r,p.cell_fixed r,p.base_dense r,p.base_right r,p.base_left r,p.base_phase r⟩

end Pattern
end MSSC.Reserve
