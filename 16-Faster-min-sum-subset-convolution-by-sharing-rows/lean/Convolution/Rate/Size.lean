module

public import Convolution.Rate.Weights

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 1000

/-!
A finite certificate for all n. Each rank split is within one of its
nominal fraction. Complete a product raised to the denominator power
to the ideal counts for one extra coordinate. This loses a factor at
most 16 per color.
-/

namespace MSSC

def Axis (r s p u q v g : Nat) : Prop :=
  q ≤ p ∧ v ≤ u ∧ g ≤ 16*1000000 ∧
  (p*1000000)^r * (u*1000000)^s < (q*g)^r * (v*g)^s
instance (r s p u q v g : Nat) : Decidable (Axis r s p u q v g) := by unfold Axis; infer_instance

theorem axis_bound {r s p u q v g i j n : Nat} (hr : 0 < r)
    (ha : Axis r s p u q v g) (hi : i+j=n) (hj : j = mode n r s) (hq : 0 < q) (hv : 0 < v) :
    (p^i*u^j)*1000000^n ≤ (q^i*v^j) * (16*g^n) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
  have hs : (r+s)*j ≤ s*(n+1) := hj.symm ▸ mode_lower hr n s
  have he : (r+s)*i ≤ r*(n+1) := by
    have h : (r+s)*n = (r+s)*i+(r+s)*j := by rw [← Nat.mul_add,hi]
    have hu : s*(n+1) < (r+s)*(j+1) := hj.symm ▸ mode_upper hr n s
    rw [Nat.mul_add _ j 1,Nat.mul_one] at hu
    rw [Nat.add_mul r s n] at h
    rw [Nat.mul_add s n 1,Nat.mul_one] at hu
    rw [Nat.mul_add r n 1,Nat.mul_one]
    omega
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le hs
  have hc := Nat.pow_le_pow_left (Nat.le_of_lt h₄) (n+1)
  rw [Nat.mul_pow _ _ (n+1),Nat.mul_pow _ _ (n+1),← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at hc
  simp only [Nat.mul_pow] at hc
  have hn : r*(n+1)+s*(n+1) = (r+s)*n + (r+s) := by rw [← Nat.add_mul,Nat.mul_add,Nat.mul_one]
  have h₅ : p^(r*(n+1))*u^(s*(n+1))*1000000^((r+s)*n+(r+s)) ≤
      q^(r*(n+1))*v^(s*(n+1))*g^((r+s)*n+(r+s)) := by
    rw [← hn,Nat.pow_add,Nat.pow_add g]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hc (Nat.le_of_eq (by ac_rfl)))
  rw [ea,eb,Nat.pow_add p,Nat.pow_add u,Nat.pow_add q,Nat.pow_add v,Nat.pow_add 1000000,
    Nat.pow_add g] at h₅
  apply (Nat.pow_le_pow_iff_left (show r+s ≠ 0 by omega)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^a*v^b*1000000^(r+s) from
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos hv)) (Nat.pow_pos (by decide)))
  have h₆ := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ a) (Nat.pow_le_pow_left h₂ b)
  have h₇ := Nat.pow_le_pow_left h₃ (r+s)
  rw [Nat.mul_pow] at h₇
  simp only [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm i (r+s),Nat.mul_comm j (r+s),
    Nat.mul_comm n (r+s)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₆))
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ ?_)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₇))
  exact Nat.le_of_eq (by ac_rfl)

/-- Square the charge. Within a band, the bound on its logarithm
is affine in the union rank, so either endpoint can be worst. -/
def EndCheck (i d a b c r s : Nat) : Prop :=
  0 < d ∧ i ≤ d ∧
  (max a b*b)^i * (c*c)^(d-i) * s^(2*d) < (1000000*r)^(2*d)
instance (i d a b c r s : Nat) : Decidable (EndCheck i d a b c r s) := by
  unfold EndCheck
  infer_instance

def Certificate (j : Bias) (v : Price) (a b c r s : Nat) : Prop :=
  v.den.good ∧
  Axis j.a₀ j.a₁ v.num.A v.num.x v.den.A v.den.x a ∧
  Axis j.b₀ j.b₁ v.num.B v.num.y v.den.B v.den.y b ∧
  Axis j.c₀ j.c₁ v.num.C v.num.z v.den.C v.den.z c ∧
  EndCheck j.lo j.ld a b c r s ∧
  EndCheck j.hi j.hd a b c r s

instance (j : Bias) (v : Price) (a b c r s : Nat) : Decidable (Certificate j v a b c r s) := by
  unfold Certificate
  infer_instance

theorem shiftPowers {p q i j u v : Nat} (he : i+j=u+v) (hu : i ≤ u) (hp : q ≤ p) :
    p^i * q^j ≤ p^u * q^v := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [show j=w+v by omega,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

theorem pairedPowers (t : Profile) (a b : Nat) :
    (a^t.a * b^t.b)^2 ≤ (max a b * b)^(t.a+t.b) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le t.ordered
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_max_left a b) t.a)
    (Nat.le_refl (b^t.a))
  have he := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_max_right a b) u)
    (Nat.le_refl (b^u))
  apply Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) he) (Nat.le_of_eq ?_))
  · simp only [hu,Nat.pow_add,Nat.pow_two]; ac_rfl
  · simp only [hu,Nat.pow_add,Nat.pow_two,Nat.mul_pow]; ac_rfl

theorem EndCheck.cap {i d a b c r s : Nat} (h : EndCheck i d a b c r s) (t : Profile)
    (hn : (d*(t.a+t.b) ≤ i*t.n ∧ c*c ≤ max a b*b) ∨
          (i*t.n ≤ d*(t.a+t.b) ∧ max a b*b ≤ c*c)) :
    a^t.a * b^t.b * c^t.c * s^t.n ≤ 1000000^t.n * r^t.n := by
  obtain ⟨hd,hi,hc⟩ := h
  have he : (t.a+t.b)*d+t.c*d = i*t.n+(d-i)*t.n := by
    rw [← Nat.add_mul,← Nat.add_mul,Nat.add_sub_of_le hi,Nat.mul_comm d t.n]
    rfl
  have hs : (max a b*b)^((t.a+t.b)*d) * (c*c)^(t.c*d) ≤
      (max a b*b)^(i*t.n) * (c*c)^((d-i)*t.n) := by
    rw [Nat.mul_comm (t.a+t.b)] at he ⊢
    rcases hn with ⟨hu,hp⟩ | ⟨hu,hp⟩
    · exact shiftPowers he hu hp
    · rw [Nat.mul_comm, Nat.mul_comm ((max a b*b)^(i*t.n))]
      exact shiftPowers (by omega) (by omega) hp
  apply (Nat.pow_le_pow_iff_left (show 2*d ≠ 0 from Nat.ne_of_gt (Nat.mul_pos (by decide) hd))).mp
  have hp := Nat.pow_le_pow_left (pairedPowers t a b) d
  have hh := Nat.pow_le_pow_left (Nat.le_of_lt hc) t.n
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at hh
  apply Nat.le_trans _ (Nat.le_trans hh ?_)
  · rw [Nat.mul_pow,Nat.mul_pow, Nat.pow_mul (a^t.a * b^t.b),
      Nat.pow_mul (c^t.c),Nat.pow_two (c^t.c),← Nat.mul_pow c c,← Nat.pow_mul (c*c),
      ← Nat.pow_mul s t.n (2*d),← Nat.pow_mul s (2*d) t.n,
      Nat.mul_comm t.n (2*d)]
    apply Nat.mul_le_mul_right
    rw [← Nat.pow_mul (max a b*b)] at hp
    exact Nat.le_trans (Nat.mul_le_mul_right _ hp) hs
  · rw [← Nat.pow_mul, Nat.mul_comm (2*d),Nat.pow_mul,Nat.mul_pow]
    exact Nat.le_refl _

theorem Certificate.cap {v : Price} {a b c r s : Nat} {t : Profile}
    (h : Certificate t.bias v a b c r s) :
    a^t.a * b^t.b * c^t.c * s^t.n ≤ 1000000^t.n * r^t.n := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := h
  rcases Nat.le_total (c*c) (max a b*b) with hu|hu
  · exact h₂.cap t (.inl ⟨t.region.2,hu⟩)
  · exact h₁.cap t (.inr ⟨t.region.1,hu⟩)

theorem Charge.certified {t : Profile} {w z a b c r s : Nat} {v : Price}
    (h : Charge t w z v) (e : Certificate t.bias v a b c r s) :
    w*s^t.n ≤ z*(4096*r^t.n) := by
  have ht := Certificate.cap e
  obtain ⟨hg,h₁,h₂,h₃,_⟩ := e
  apply h.cancel hg
  obtain ⟨hA,hB,hC,hx,hy,hz⟩ := hg
  have h₄ := axis_bound t.band.a_pos h₁ t.splitA rfl hA hx
  have h₅ := axis_bound t.band.b_pos h₂ t.splitB rfl hB hy
  have h₆ := axis_bound t.band.c_pos h₃ t.splitC rfl hC hz
  have h₇ := Nat.mul_le_mul_right (s^t.n) (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₅) h₆)
  have h₈ := Nat.mul_le_mul_left (v.den.cost t*4096) ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 1000000^t.n from Nat.pow_pos (by decide))
  apply Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h₇ ?_)
  · rw [show 1000000^t.n = 1000000^t.a*1000000^t.b*1000000^t.c by
      rw [Profile.n,Nat.pow_add,Nat.pow_add]]
    unfold Six.cost; ac_rfl
  apply Nat.le_trans _ (Nat.le_trans h₈ (Nat.le_of_eq (by ac_rfl)))
  exact Nat.le_of_eq (by unfold Six.cost; rw [show 4096 = 16*16*16 by decide]; ac_rfl)

end MSSC
