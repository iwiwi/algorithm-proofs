module

public import Fast.Factor

@[expose] public section
namespace Fast
open Mat
set_option synthInstance.maxSize 512

variable {F A I J D V : Type} [Field F]

theorem spectral_power [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    {E M : Mat F A A} {s : A → F} (h : E ⊚ M = diag s ⊚ E) :
    power J E ⊚ power J M = diag (fun t => ∏ j, s (t j)) ⊚ power J E := by
  unfold power
  rw [tensor_mul]
  simp only [h]
  rw [← tensor_mul,tensor_diag]

theorem spectral_one [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    {E M : Mat F A A} {s : A → F} (h : E ⊚ M = diag s ⊚ E) (j : J) :
    power J E ⊚ oneAxis j M = diag (fun t => s (t j)) ⊚ power J E := by
  have e (k : J) :
      E ⊚ (if j = k then M else idm F A) =
      diag (fun t => if j = k then s t else 1) ⊚ E := by
    by_cases he : j=k
    · simp [he,h]
    simp only [ite_eq_right he,mul_id]
    exact (id_mul E).symm
  unfold oneAxis power
  rw [tensor_mul]
  simp only [e]
  rw [← tensor_mul,tensor_diag]
  simp

theorem diag_kron [DecidableEq A] [DecidableEq I] (s : A → F) (t : I → F) :
    diag s ⊠ diag t = diag (fun x => s x.1*t x.2) := by
  funext x y
  by_cases h : y.1 = x.1 <;> simp [diag,kron,Prod.ext_iff,h,mul_ite]

variable [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def stack (V J D : Type) [Fintype J] [Fintype D] [DecidableEq V]
    (M : Mat F A A) := idm F V ⊠ power J M ⊠ power D M

theorem stack_rate [Fintype A] {M : Mat F A A} {c : ℕ} (h : Rate M c) :
    Rate (stack V J D M) ((Fintype.card J+Fintype.card D)*c) := by
  rw [Nat.add_mul,← Nat.zero_add (Fintype.card J*c+_)]
  exact (Rate.idm F V).kron (h.power.kron h.power)

theorem stack_mul [Fintype A] (E M : Mat F A A) :
    stack V J D E ⊚ stack V J D M = stack V J D (E ⊚ M) := by
  rw [stack,stack,stack,mul_kron,mul_kron,id_mul,power,power,power,power,
    tensor_mul,tensor_mul]
  rfl

omit [Fintype V] in
theorem stack_id [DecidableEq A] :
    stack V J D (idm F A) = idm F (V × Shape J D A) := by
  rw [stack,power,power,tensor_id,tensor_id,kron_id,kron_id]

theorem stack_back (h2 : (2:F) ≠ 0) :
    stack V J D (inverse F I) ⊚ stack V J D (forward F I) = idm F _ := by
  rw [stack_mul,inverse_forward h2,stack_id]

/-- The sign of a query at a frequency is indexed by one bit. -/
noncomputable def signs (t : V × Grid I J D) (j : J) :=
  eigen (t.2.1 j) + ∑ d, eigen (t.2.2 d)

theorem spectral_query (h2 : (2:F) ≠ 0) (j : J) :
    stack V J D (forward F I) ⊚ (idm F V ⊠ query F I D j) =
    diag (fun t => chi F (signs t j)) ⊚ stack V J D (forward F I) := by
  rw [stack,query,along_tensor,mul_kron,mul_kron,
    spectral_one (forward_axis h2),spectral_power (forward_axis h2),
    ← mul_kron,diag_kron,← mul_kron]
  have ei : idm F V = diag (fun _ : V => (1:F)) := rfl
  congr 1
  rw [ei,diag_kron]
  simp [signs,chi_add,chi_sum]

theorem spectral_total (h2 : (2:F) ≠ 0) (hm : Fintype.card J % 2 = 1) :
    stack V J D (forward F I) ⊚ stack V J D (axisH F I) =
      diag (fun t => chi F (∑ j, signs t j)) ⊚ stack V J D (forward F I) := by
  rw [stack,stack,mul_kron,mul_kron,spectral_power (forward_axis h2),
    spectral_power (forward_axis h2),← mul_kron,diag_kron,← mul_kron]
  have ei : idm F V = diag (fun _ : V => (1:F)) := rfl
  congr 1
  rw [ei,diag_kron]
  simp only [one_mul,signs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Letters.bit_nat_one hm,chi_add,chi_sum]

theorem spectral_stage (h2 : (2:F) ≠ 0) (b : J → F) (x : V × Grid I J D → F)
    (t : V × Grid I J D) :
    act (stack V J D (forward F I)) (batchStage V b x) t =
      (∑ j, b j * chi F (signs t j)) * act (stack V J D (forward F I)) x t := by
  have e : batchStage V b x =
      fun y => ∑ j, b j * act (idm F V ⊠ query F I D j) x y := by
    funext y
    simp only [batchStage,stage,act_kron,act_id]
  rw [e,act_sum (stack V J D (forward F I)) b
    (fun j => act (idm F V ⊠ query F I D j) x),Finset.sum_mul]
  apply Fintype.sum_congr
  intro j
  rw [← act_mul,spectral_query h2,act_mul,act_diag,mul_assoc]

end Fast
