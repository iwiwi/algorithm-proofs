module

public import Fast.Batch

@[expose] public section
namespace Fast
open Mat
set_option synthInstance.maxSize 512

variable {F I J D V A : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

def axisLayout (I : Type) : Bits (I ⊕ I) ≃ Axis I :=
  (Equiv.sumArrowEquivProdArrow I I Bit).trans
    ⟨fun x => (x.1+x.2,x.2),fun x => (x.1+x.2,x.2),
      by intro x; simp [add_assoc],by intro x; simp [add_assoc]⟩

omit [DecidableEq I] in
theorem axis_dot (x y : Bits (I ⊕ I)) :
    dot x y = ip (axisLayout I x) (axisLayout I y) := by
  rw [← ip_expand]
  unfold dot
  rw [Fintype.sum_sum_type]
  simp only [axisLayout,Equiv.trans_apply,Equiv.coe_fn_mk,add_assoc,bits_twice,add_zero]
  rfl

theorem rate_axis {c : ℕ} (h : Rate (walsh F (I ⊕ I)) c) :
    Rate (axisH F I) (c+1) := by
  apply (h.scalar (denom F I)⁻¹).eq (axisLayout I).symm
  intro x y
  simp [walsh,axis_dot,axisH]

def flatten (J I : Type) : Bits (J × (I ⊕ I)) ≃ (J → Axis I) :=
  (Equiv.curry J (I ⊕ I) Bit).trans (Equiv.arrowCongr (Equiv.refl J) (axisLayout I))

omit [DecidableEq J] in
theorem flat_walsh (h2 : (2:F) ≠ 0) (x y : Bits (J × (I ⊕ I))) :
    walsh F _ x y = denom F I ^ (Fintype.card J) *
      power J (axisH F I) (flatten J I x) (flatten J I y) := by
  rw [walsh,dot,Fintype.sum_prod_type,chi_sum]
  rw [← Finset.card_univ (α:=J),← Finset.prod_const,power,tensor,← Finset.prod_mul_distrib]
  apply Fintype.prod_congr
  intro j
  change chi F (dot (fun i => x (j,i)) (fun i => y (j,i))) = _
  rw [axis_dot,axisH,← mul_assoc,mul_inv_cancel₀ (denom_ne h2),one_mul]
  rfl

abbrev Address (J D I : Type) := (J × (I ⊕ I)) ⊕ (D × (I ⊕ I))

def gridLayout (I J D : Type) : Bits (Address J D I) ≃ Grid I J D :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (flatten J I) (flatten D I))

def coreMap (F I J D : Type) [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype D] := power J (axisH F I) ⊠ power D (axisH F I)

omit [DecidableEq J] [DecidableEq D] in
theorem grid_walsh (h2 : (2:F) ≠ 0) (x y : Bits (Address J D I)) :
    walsh F _ x y = (denom F I ^ (Fintype.card J) * denom F I ^ (Fintype.card D)) *
      coreMap F I J D (gridLayout I J D x) (gridLayout I J D y) := by
  rw [walsh,dot,Fintype.sum_sum_type,chi_add]
  change walsh F _ (fun i => x (.inl i)) (fun i => y (.inl i)) *
    walsh F _ (fun i => x (.inr i)) (fun i => y (.inr i)) = _
  rw [flat_walsh h2,flat_walsh h2,mul_mul_mul_comm]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem sum_walsh (x y : Bits (I ⊕ J)) :
    walsh F _ x y = (walsh F I ⊠ walsh F J)
      (Equiv.sumArrowEquivProdArrow I J Bit x) (Equiv.sumArrowEquivProdArrow I J Bit y) := by
  rw [walsh,dot,Fintype.sum_sum_type,chi_add]
  rfl

theorem rate_sum {c e : ℕ} (h : Rate (walsh F I) c) (k : Rate (walsh F J) e) :
    Rate (walsh F (I ⊕ J)) (c+e) :=
  (h.kron k).eq (Equiv.sumArrowEquivProdArrow _ _ _) sum_walsh

omit [DecidableEq I] in
/-- Use the reserved coordinates to perform all copies without padding. -/
theorem rate_batched [Fintype A] [DecidableEq A] {M : Mat F I I} {c : ℕ}
    (h : Cost (rows (R:=V) M) (Fintype.card (V × I)*c))
    (hv : Fintype.card V = Fintype.card (Bits A)) :
    Rate (idm F (Bits A) ⊠ M) c := by
  have k : Rate (idm F V ⊠ M) c := by
    apply h.eq
    intro x y; rw [act_kron,act_id]; rfl
  let e := Fintype.equivOfCardEq hv
  apply k.eq (Equiv.prodCongr e.symm (Equiv.refl I))
  intro x y
  simp [kron,idm]

omit [DecidableEq I] in
theorem stack_flat {r c : ℕ} {M : Mat F I I}
    (h : Cost (rows (R:=Fin r) (idm F V ⊠ M))
      (r * (Fintype.card V*Fintype.card I)*c)) :
    Cost (rows (R:=Fin r × V) M) (Fintype.card ((Fin r × V) × I)*c) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc r]
  apply ((h.pre (Equiv.prodAssoc _ _ _).symm).post (Equiv.prodAssoc _ _ _)).eq
  intro x t
  rw [rows,act_kron,act_id]
  rfl

theorem layout [Fintype A] [DecidableEq A] {r c : ℕ} (h2 : (2:F) ≠ 0)
    (h : Cost (rows (R:=Fin r) (stack V J D (axisH F I)))
      (r * (Fintype.card V*Fintype.card (Grid I J D))*c))
    (hv : r * Fintype.card V = 2^Fintype.card A) :
    Rate (walsh F (A ⊕ Address J D I)) (c + Fintype.card A*3 + 1) := by
  have he : Fintype.card (Fin r × V) = Fintype.card (Bits A) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,hv]
  have ha := rate_batched (M:=coreMap F I J D) (stack_flat h) he
  have hb : Rate (walsh F A ⊠ idm F (Grid I J D)) (Fintype.card A*3) := by
    simpa using (naive F A).kron (Rate.idm F (Grid I J D))
  have hc := ha.mul hb
  rw [mul_kron,mul_id,id_mul] at hc
  let a := (Equiv.sumArrowEquivProdArrow A (Address J D I) Bit).trans
    (Equiv.prodCongr (Equiv.refl _) (gridLayout I J D))
  apply (hc.scalar (denom F I ^ (Fintype.card J)*denom F I ^ (Fintype.card D))).eq a
  intro x y
  rw [sum_walsh,kron,grid_walsh h2,mul_left_comm]
  rfl

end Fast
