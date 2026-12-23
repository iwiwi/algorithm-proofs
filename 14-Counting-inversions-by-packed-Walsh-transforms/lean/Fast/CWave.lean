module

public import Fast.CBand

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F X I D : Type} [Field F] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem axis_square (h2 : (2:F) ≠ 0) : axisH F I ⊚ axisH F I = idm F _ := by
  have e : forward F I ⊚ (axisH F I ⊚ axisH F I) = forward F I := by
    rw [← mul_assoc',forward_axis h2,mul_assoc',forward_axis h2,← mul_assoc']
    have hd : diag (fun x : Axis I => chi F (eigen x)) ⊚
        diag (fun x => chi F (eigen x)) = idm F _ := by
      funext i j
      rw [diag_mul]
      by_cases h : j=i <;> simp [diag,idm,h]
    rw [hd,id_mul]
  have h := congrArg (fun M => inverse F I ⊚ M) e
  simpa only [← mul_assoc',inverse_forward h2,id_mul] using h

theorem power_square (h2 : (2:F) ≠ 0) :
    power D (axisH F I) ⊚ power D (axisH F I) = idm F _ := by
  rw [power,tensor_mul]
  simp only [axis_square h2,tensor_id]

theorem one_rate {A : Mat F X X} {c : ℕ} (hc : Rate A c) (j : D) :
    Rate (oneAxis j A) c := by
  let e : (D → X) ≃ Rest j X × X :=
    (Equiv.piSplitAt j (fun _ => X)).trans (Equiv.prodComm _ _)
  rw [← Nat.zero_add c]
  apply ((Rate.idm F (Rest j X)).kron hc).eq e
  intro x y
  rw [oneAxis_apply (x:=(x,fun _ : Unit => x j)) (y:=(y,fun _ => y j))]
  change _ = (if rest j (y,fun _ : Unit => y j) = rest j (x,fun _ : Unit => x j) then 1 else 0)*A (x j) (y j)
  simp only [eq_comm (a:=rest j (y,fun _ : Unit => y j)),ite_mul,one_mul,zero_mul]

def wave (I : Type) [Fintype I] [DecidableEq I] (b : D → F) :
    Mat F (D → Axis I) (D → Axis I) :=
  fun i k => ∑ j, b j * oneAxis j (axisH F I) i k

theorem wave_act (b : D → F) (x : (D → Axis I) → F) (i : D → Axis I) :
    act (wave I b) x i = ∑ j, b j * act (oneAxis j (axisH F I)) x i := by
  simp only [act,wave,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem wave_spectral (h2 : (2:F) ≠ 0) (b : D → F) :
    power D (forward F I) ⊚ wave I b =
      diag (fun t => ∑ j, b j * chi F (eigen (t j))) ⊚ power D (forward F I) := by
  apply mat_ext
  intro x
  funext i
  rw [act_mul,act_mul,act_diag]
  rw [show act (wave I b) x = _ from funext (wave_act b x),act_sum _ b
    (fun j => act (oneAxis j (axisH F I)) x),Finset.sum_mul]
  apply Fintype.sum_congr
  intro j
  rw [← act_mul,spectral_one (forward_axis h2),act_mul,act_diag,mul_assoc]

theorem wave_naive {c : ℕ} (hc : Rate (axisH F I) c) (b : D → F) :
    Rate (wave I b) (Fintype.card D*(c+2)+1) := by
  have h := Cost.sum (f:=fun j x i => b j * act (oneAxis j (axisH F I)) x i)
    (fun j => Cost.scalar (one_rate hc j) (fun _ => b j))
  exact (h.eq (fun x i => (wave_act b x i).symm)).more (le_of_eq (by ring))

def maskBits (C : D → Bool) (v : Bits D) : Bits D := fun i => if C i then v i else 0

theorem partial_spectral (h2 : (2:F) ≠ 0) (C : D → Bool) :
    power D (forward F I) ⊚ partH C (axisH F I) =
      diag (fun t => chi F (∑ j, maskBits C (fun k => eigen (t k)) j)) ⊚
        power D (forward F I) := by
  have e (j : D) :
      forward F I ⊚ (if C j then axisH F I else idm F (Axis I)) =
      diag (fun x => chi F (if C j then eigen x else 0)) ⊚ forward F I := by
    cases h : C j
    · simp only [Bool.false_eq_true,ite_false,mul_id,chi_zero]
      exact (id_mul _).symm
    · simp [forward_axis h2]
  unfold partH power
  rw [tensor_mul]
  simp only [e]
  rw [← tensor_mul,tensor_diag]
  simp only [maskBits,chi_sum]

def weight (F : Type) [Field F] (C : D → Bool) : D → F := fun j => if C j then 1 else 0

omit [DecidableEq D] in
theorem weight_sum (C : D → Bool) (x : Bits D) :
    (∑ j, weight F C j * chi F (x j)) =
      ((Fintype.card D:F) - ∑ j, if C j then 0 else 1) - 2*(ones (maskBits C x) : F) := by
  have h (j : D) : weight F C j * chi F (x j) =
      chi F (maskBits C x j) - (if C j then 0 else 1) := by
    cases h : C j <;> simp [weight,maskBits,h]
  rw [Fintype.sum_congr _ _ h,Finset.sum_sub_distrib,sum_signs]
  ring

end Fast.Cascade
