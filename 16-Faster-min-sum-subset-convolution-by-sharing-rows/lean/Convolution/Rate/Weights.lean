module

public import Convolution.Cover.Profile

@[expose] public section
set_option autoImplicit false

/-!
## Six weights

There are three prefix ranks and three suffix ranks. Use a pair of
six-tuples for an upper bound by a product of rational powers. Multiplication
and conversion back to integers will suffice throughout.
-/

namespace MSSC

structure Six where
  A : Nat
  B : Nat
  C : Nat
  x : Nat
  y : Nat
  z : Nat

namespace Six

def cost (v : Six) (t : Profile) :=
  (v.A^t.A * v.B^t.B * v.C^t.C) * (v.x^t.x * v.y^t.y * v.z^t.z)

def combine (u v : Six) : Six :=
  ⟨u.A*v.A, u.B*v.B, u.C*v.C, u.x*v.x, u.y*v.y, u.z*v.z⟩

theorem combined (u v : Six) (t : Profile) :
    (combine u v).cost t = u.cost t * v.cost t := by
  simp only [cost,combine,Nat.mul_pow]
  ac_rfl

def block (m d : Nat) : Six := ⟨m,m,m,d,d,d⟩

theorem block_cost (m d : Nat) (t : Profile) :
    (block m d).cost t = m^t.m * d^t.d := by
  simp only [Profile.m,Profile.p,Profile.d,Profile.k,cost,block,Nat.pow_add]

def good (v : Six) := 0 < v.A ∧ 0 < v.B ∧ 0 < v.C ∧ 0 < v.x ∧ 0 < v.y ∧ 0 < v.z
instance (v : Six) : Decidable v.good := by unfold good; infer_instance

theorem pos {v : Six} (t : Profile) (h : v.good) : 0 < v.cost t := by
  obtain ⟨ha,hb,hc,hx,hy,hz⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb)) (Nat.pow_pos hc))
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hx) (Nat.pow_pos hy)) (Nat.pow_pos hz))

end Six

structure Price where
  num : Six
  den : Six

def Price.times (v w : Price) : Price := ⟨v.num.combine w.num,v.den.combine w.den⟩
infixl:70 " ⊙ " => Price.times

def Charge (t : Profile) (a b : Nat) (v : Price) : Prop :=
  a * v.den.cost t ≤ b * v.num.cost t

theorem Charge.mul {t : Profile} {a b c d : Nat} {u v : Price}
    (h : Charge t a b u) (g : Charge t c d v) : Charge t (a*c) (b*d) (u ⊙ v) := by
  unfold Charge at *
  simp only [Price.times,Six.combined]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul h g) (Nat.le_of_eq (by ac_rfl)))

theorem Charge.cancel {t : Profile} {a b r s : Nat} {v : Price} (h : Charge t a b v)
    (hd : v.den.good) (he : v.num.cost t * r ≤ v.den.cost t * s) :
    a * r ≤ b * s := by
  apply Nat.le_of_mul_le_mul_left _ (Six.pos t hd)
  calc
    _ = (a*v.den.cost t)*r := by ac_rfl
    _ ≤ (b*v.num.cost t)*r := Nat.mul_le_mul_right _ h
    _ = b*(v.num.cost t*r) := Nat.mul_assoc ..
    _ ≤ b*(v.den.cost t*s) := Nat.mul_le_mul_left _ he
    _ = _ := by ac_rfl

/-- A mode estimate for each color pays for the cover frequency. -/
def drawPrice (j : Bias) (m d : Nat) : Price :=
  ⟨⟨(m+d)*j.a₀,(m+d)*j.b₀,(m+d)*j.c₀,(m+d)*j.a₁,(m+d)*j.b₁,(m+d)*j.c₁⟩,
   ⟨m*(j.a₀+j.a₁),m*(j.b₀+j.b₁),m*(j.c₀+j.c₁),d*(j.a₀+j.a₁),d*(j.b₀+j.b₁),d*(j.c₀+j.c₁)⟩⟩

theorem Profile.draw (t : Profile) (u v : Nat) :
    Charge t t.count (t.cushion*t.freq) (drawPrice t.bias u v) := by
  have h₁ : (t.bias.a₀+t.bias.a₁)^t.a ≤
      (t.a+1)*(binom t.a t.x * (t.bias.a₀^t.A*t.bias.a₁^t.x)) :=
    mode_mass t.band.a_pos _ t.bias.a₁
  have h₂ : (t.bias.b₀+t.bias.b₁)^t.b ≤
      (t.b+1)*(binom t.b t.y * (t.bias.b₀^t.B*t.bias.b₁^t.y)) :=
    mode_mass t.band.b_pos _ t.bias.b₁
  have h₃ : (t.bias.c₀+t.bias.c₁)^t.c ≤
      (t.c+1)*(binom t.c t.z * (t.bias.c₀^t.C*t.bias.c₁^t.z)) :=
    mode_mass t.band.c_pos _ t.bias.c₁
  have h := Nat.mul_le_mul (binom_parts t.dim u v) (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)
  have he : (t.a+1)*(t.b+1)*(t.c+1) ≤ t.cushion :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ t.a_le) (Nat.succ_le_succ t.b_le))
      (Nat.succ_le_succ t.c_le)
  unfold Charge
  simp only [drawPrice,Six.cost,Nat.mul_pow]
  apply Nat.le_trans _ (Nat.le_trans h ?_)
  · rw [← t.splitA,← t.splitB,← t.splitC]
    simp only [count,m,d,p,k,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))
    rw [← t.dim]
    simp only [freq,m,d,p,k,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)

end MSSC
