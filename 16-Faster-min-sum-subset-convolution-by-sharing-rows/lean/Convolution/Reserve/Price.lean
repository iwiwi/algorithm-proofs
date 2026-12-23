module

public import Convolution.Reserve.Scale
public import Convolution.Reserve.Loops
public import Convolution.Flow.Room

@[expose] public section
set_option autoImplicit false

namespace MSSC.Reserve

theorem block_discount : 4*1023^2048 < 1024^2048 := by decide +kernel

theorem discount {r s : Nat} (h : 2048*s ≤ r) :
    4^s*1023^r ≤ 1024^r := by
  have a : 4^s*1023^(2048*s) ≤ 1024^(2048*s) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt block_discount) _
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
  rw [hb,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul a (Nat.pow_le_pow_left (by decide) _)

namespace Pattern
variable (p : Pattern)

def reps (n : Nat) := n / p.data.N
def dims (n : Nat) := p.plan (p.reps n)
theorem used (n : Nat) : p.data.N*p.reps n ≤ n := Nat.mul_div_le _ _
theorem rounded (n : Nat) : n ≤ p.data.N*p.reps n + 3500 := by
  have h := Nat.mod_add_div n p.data.N
  have h' := Nat.mod_lt n (show 0 < p.data.N from Nat.lt_of_lt_of_le (by decide) p.widths.1)
  have := p.widths.2.1
  unfold reps
  omega

theorem dims_le (n : Nat) : (p.dims n).n ≤ n :=
  Nat.le_trans (Nat.mul_le_mul_right _ p.widths.2.2.1) (p.used _)
theorem dims_lo (n : Nat) : n ≤ 2*(p.dims n).n+3500 := by
  apply Nat.le_trans (p.rounded _)
  apply Nat.add_le_add_right
  exact Nat.le_trans (Nat.mul_le_mul_right _ p.widths.2.2.2.1) (Nat.le_of_eq (Nat.mul_assoc ..))

theorem capacity (r : Nat) : 2048*span (p.plan r).capacity ≤ r := by
  have h := Nat.mul_div_le (p.plan r).capacity steps
  have g : (p.plan r).capacity ≤ 512*r :=
    Nat.le_trans (p.plan r).capacity_le (Nat.mul_le_mul_right r p.widths.2.2.2.2)
  unfold span steps at *
  omega

theorem gear_bound (n : Nat) : (p.dims n).boost ≤ gear n := by
  change p.data.multiplier^(p.reps n) ≤ gear n
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  let r := p.reps n
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (p.used n)
  have h : p.data.multiplier^r * 1000000^(p.data.N*r) ≤ 1053514^(p.data.N*r) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left p.gear_check _
  change p.data.multiplier^r * 1000000^n ≤ 1053514^n
  conv => lhs; rhs; rw [hy,Nat.pow_add]
  conv => rhs; rw [hy,Nat.pow_add]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

theorem scratch (r : Nat) : (p.plan r).room ≤ 8*p.data.price^r := by
  let w := p.data
  have h₁ : 3^(w.m*r) ≤ w.price^r := by
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < 2^(w.k*r) from Nat.pow_pos (by decide)))
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt p.room_check.1) _
  have h₂ : 2^(w.m*r)*2^(w.d*r)*2^(w.k*r) ≤ w.price^r := by
    simp only [Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt p.room_check.2.1) _
  have h₃ : 3^(w.d*r) ≤ w.price^r := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt p.room_check.2.2) _
  have h₄ : (p.plan r).stock ≤ w.price^r := by
    refine Nat.max_le.mpr ⟨p.leader_cap r,Nat.max_le.mpr ⟨p.right_cap r,?_⟩⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left ..)) (p.level_cap r)
  have h₅ : w.budget r / (w.multiplier^r+1) + 1 ≤ 4*w.price^r := by
    have h : w.budget r / (w.multiplier^r+1) ≤ 2*w.price^r := by
      apply Nat.le_trans (Nat.div_le_div_left (Nat.le_succ _)
        (Nat.pow_pos (show 0 < w.multiplier from p.pos.2.2.2.2.1)))
      rw [Data.budget,Data.fee,Nat.mul_pow,← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.pow_pos p.pos.2.2.2.2.1)]
      exact Nat.le_refl _
    have : 0 < w.price^r := Nat.pow_pos p.price_pos
    omega
  change 3^(w.m*r) + 2^(w.m*r)*2^(w.d*r)*2^(w.k*r) + (p.plan r).stock +
    3^(w.d*r) + (w.budget r / (w.multiplier^r+1) + 1) ≤ 8*w.price^r
  omega

theorem priced (r : Nat) : (p.plan r).endRoom ≤ 8*2^(p.data.N*r) := by
  let s := span (p.plan r).capacity
  have e : 4^s*p.data.price^r ≤ 2^(p.data.N*r) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 1024^r from Nat.pow_pos (by decide))
    rw [Nat.mul_assoc,← Nat.mul_pow,p.price_check,Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc,
      Nat.mul_comm (2^(p.data.N*r))]
    exact Nat.mul_le_mul_right _ (discount (p.capacity r))
  change 2^s*(2^s*(p.plan r).room) ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (p.scratch r)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 8 e)
  rw [show 4^s=(2*2)^s from rfl,Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

theorem price_bound (n : Nat) : (p.dims n).endRoom ≤ 8*2^n :=
  Nat.le_trans (p.priced _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (p.used n)))

variable {I A : Type} [Model A] {n m : I → Nat} {x : I → A}

def configure (h : Param n x m) : Configured n x (fun i => p.plan (m i)) := by
  have d (v : Nat) := (Param.const x (n := n) v).mul h
  have e := (h.power p.data.saving).bitSize.sub (.const _ 2)
  simp only [bits,Nat.add_sub_cancel] at e
  exact ⟨d _,d _,d _,d _,d _,d _,d _,e,(Small.const 2).mul (h.power p.data.fee).small⟩

def shape (h : Param n x m) : Configured n x (fun i => p.dims (m i)) :=
  p.configure (h.div p.data.N)

end Pattern
end MSSC.Reserve
