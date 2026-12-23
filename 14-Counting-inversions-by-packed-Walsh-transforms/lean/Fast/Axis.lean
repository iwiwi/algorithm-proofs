module

public import Fast.Eigen

@[expose] public section
namespace Fast
open Mat

/-- Two half-width fields in the coordinates (u,v) for the ordinary bit vector
(u+v,v). The addition is bitwise exclusive or. -/
abbrev Axis (I : Type) := Bits I × Bits I

variable {I F : Type} [Field F] [Fintype I]

def ip (x y : Axis I) := dot x.1 y.1 + dot x.1 y.2 + dot x.2 y.1

theorem ip_comm (x y : Axis I) : ip x y = ip y x := by
  unfold ip
  rw [dot_comm x.1 y.1,dot_comm x.1 y.2,dot_comm x.2 y.1]
  ac_rfl

theorem ip_add (x y z : Axis I) : ip (x+y) z = ip x z + ip y z := by
  simp only [ip,Prod.fst_add,Prod.snd_add,dot_add]
  ac_rfl

theorem ip_add_right (x y z : Axis I) : ip x (y+z) = ip x y + ip x z := by
  rw [ip_comm,ip_add,ip_comm y,ip_comm z]

@[simp] theorem ip_zero (x : Axis I) : ip x 0 = 0 := by simp [ip]
@[simp] theorem zero_ip (x : Axis I) : ip 0 x = 0 := by simp [ip]
omit [Fintype I] in
@[simp] theorem axis_twice (x : Axis I) : x+x = 0 := by ext <;> simp

theorem ip_expand (x y : Axis I) :
    dot (x.1+x.2) (y.1+y.2) + dot x.2 y.2 = ip x y := by
  unfold ip
  rw [dot_add,dot_add_right,dot_add_right,← add_assoc _ (dot x.2 y.1) (dot x.2 y.2),
      add_assoc _ (dot x.2 y.2),bit_twice,add_zero]

variable [DecidableEq I]

def denom (F I : Type) [Field F] [DecidableEq I] [Fintype I] : F := Fintype.card (Bits I)

theorem denom_ne (h2 : (2:F) ≠ 0) : denom F I ≠ 0 := by
  rw [denom,Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_ne_zero _ h2

def axisH (F I : Type) [Field F] [Fintype I] [DecidableEq I] : Mat F (Axis I) (Axis I) :=
  fun t x => (denom F I)⁻¹ * chi F (ip t x)

def halfH (F I : Type) [Field F] [Fintype I] [DecidableEq I] : Mat F (Axis I) (Axis I) :=
  Mat.idm F (Bits I) ⊠ walsh F I

def backH (F I : Type) [Field F] [Fintype I] [DecidableEq I] : Mat F (Axis I) (Axis I) :=
  fun t x => (denom F I)⁻¹ * halfH F I t x

def phase (t : Axis I) := dot t.1 t.2

theorem half_act (x : Axis I → F) (t : Axis I) :
    act (halfH F I) x t = ∑ v, chi F (dot t.2 v) * x (t.1,v) := by
  rw [halfH,act_kron,act_id]
  rfl

theorem back_half (h2 : (2:F) ≠ 0) :
    backH F I ⊚ halfH F I = Mat.idm F (Axis I) := by
  have e : backH F I ⊚ halfH F I =
      fun x y => (denom F I)⁻¹ * (halfH F I ⊚ halfH F I) x y := by
    funext i j
    simp only [backH,mul,Finset.mul_sum,mul_assoc]
  rw [e,halfH,mul_kron,id_mul]
  funext x y
  simp only [kron,walsh_sq h2,idm,Prod.ext_iff]
  by_cases ha : x.1 = y.1
  · by_cases hb : x.2 = y.2
    · simp only [ha,hb,ite_true,true_and,one_mul]
      exact inv_mul_cancel₀ (denom_ne h2)
    · simp [ha,hb,Ne.symm hb]
  · simp [Ne.symm ha]

theorem half_rate {c : ℕ} (h : Rate (walsh F I) c) : Rate (halfH F I) c := by
  rw [← Nat.zero_add c]
  exact (Rate.idm _ _).kron h

theorem axis_entry (h2 : (2:F) ≠ 0) (t x : Axis I) :
    (halfH F I ⊚ axisH F I) t x = chi F (phase t) * halfH F I t.swap x := by
  change act (halfH F I) (fun u => axisH F I u x) t = _
  rw [half_act]
  have he : ∀ v, chi F (dot t.2 v) * axisH F I (t.1,v) x =
      ((denom F I)⁻¹ * chi F (dot t.1 x.1 + dot t.1 x.2)) *
      (walsh F I t.2 v * walsh F I v x.1) := by
    intro v
    simp only [axisH,ip,chi_add,walsh]
    ring
  simp only [he,← Finset.mul_sum]
  change _ * (walsh F I ⊚ walsh F I) t.2 x.1 = _
  rw [walsh_sq h2]
  by_cases e : t.2 = x.1
  · simp only [phase,halfH,kron,idm,walsh,Prod.fst_swap,Prod.snd_swap,e,ite_true,one_mul,
      chi_add]
    have hn := inv_mul_cancel₀ (denom_ne (I:=I) h2)
    unfold denom at *
    linear_combination chi F (dot t.1 x.1)*chi F (dot t.1 x.2)*hn
  · simp [e,Ne.symm e,halfH,kron,idm]

theorem half_axis (h2 : (2:F) ≠ 0) (x : Axis I → F) (t : Axis I) :
    act (halfH F I) (act (axisH F I) x) t =
      chi F (phase t) * act (halfH F I) x t.swap := by
  rw [← act_mul]
  simp only [act,axis_entry h2,Finset.mul_sum,mul_assoc]

noncomputable def forward (F I : Type) [Field F] [Fintype I] [DecidableEq I] :=
  mix F (Bits I) ⊚ halfH F I

noncomputable def inverse (F I : Type) [Field F] [Fintype I] [DecidableEq I] :=
  backH F I ⊚ unmix F (Bits I)

noncomputable def eigen (t : Axis I) := phase t + orientation t

theorem inverse_forward (h2 : (2:F) ≠ 0) :
    inverse F I ⊚ forward F I = Mat.idm F (Axis I) := by
  rw [inverse,forward,mul_assoc',← mul_assoc' (unmix _ _),unmix_mix h2,id_mul,back_half h2]

theorem forward_axis (h2 : (2:F) ≠ 0) :
    forward F I ⊚ axisH F I = diag (fun t => chi F (eigen t)) ⊚ forward F I := by
  apply mat_ext
  intro x
  funext t
  rw [act_mul,act_mul,act_diag,forward,act_mul,act_mul]
  exact mix_eigen _ _ phase (fun u => dot_comm _ _) (half_axis h2 x) t

theorem forward_rate {c : ℕ} (h : Rate (walsh F I) c) : Rate (forward F I) (c+1) :=
  (half_rate h).mul (rate_pairMap _ _ _ _)

theorem inverse_rate {c : ℕ} (h : Rate (walsh F I) c) : Rate (inverse F I) (c+2) := by
  rw [show c+2 = 1+(c+1) by omega]
  exact (rate_pairMap _ _ _ _).mul ((half_rate h).scalar _)

end Fast
