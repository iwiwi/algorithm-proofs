module

public import Fast.Matrix

@[expose] public section
namespace Fast

/-- Normalized cost on square matrices. -/
def Rate {F I : Type} [Field F] [Fintype I] (M : Mat F I I) (c : ℕ) :=
  Mat.Costs M (Fintype.card I * c)

variable {F I J K A : Type} [Field F] {c d : ℕ}
open Mat

namespace Rate
variable [Fintype I] {M N : Mat F I I}

theorem more (h : Rate M c) (e : c ≤ d) : Rate M d :=
  Mat.Costs.more h (Nat.mul_le_mul_left _ e)

theorem re [Fintype J] (h : Rate M c) (e : J ≃ I) :
    Rate (Mat.re M e e) c := by
  unfold Rate
  rw [Fintype.card_congr e]
  exact Mat.Costs.re h e e

theorem eq [Fintype J] {N : Mat F J J} (h : Rate M c) (e : J ≃ I)
    (u : ∀ x y, N x y = M (e x) (e y)) : Rate N c := by
  rw [show N = Mat.re M e e from funext fun x => funext (u x)]
  exact h.re e

theorem mul (h : Rate M c) (g : Rate N d) :
    Rate (N ⊚ M) (c+d) := by
  rw [Rate,Nat.mul_add]
  exact Mat.Costs.mul h g

theorem kron [Fintype J] {N : Mat F J J} (h : Rate M c) (g : Rate N d) :
    Rate (M ⊠ N) (c+d) := by
  unfold Rate
  rw [Fintype.card_prod,show Fintype.card I * Fintype.card J * (c+d) =
    Fintype.card I * (Fintype.card J*d) + Fintype.card J * (Fintype.card I*c) by ring]
  exact Mat.Costs.kron h g

theorem idm (F : Type) [Field F] (I : Type) [Fintype I] [DecidableEq I] :
    Rate (Mat.idm F I) 0 := by
  rw [Rate,Nat.mul_zero]
  apply (Cost.reindex (F:=F) (id : I → I)).eq
  intro x i
  rw [act_id]
  rfl

theorem diag [DecidableEq I] (v : I → F) : Rate (Mat.diag v) 1 := by
  rw [Rate,Nat.mul_one]
  apply (Cost.two v (fun _ => 0) id id).eq
  intro x i
  simp

theorem dense (M : Mat F I I) : Rate M (Fintype.card I+1) :=
  Cost.linear M id

theorem scalar (h : Rate M c) (s : F) : Rate (fun y x => s*M y x) (c+1) := by
  rw [Rate,Nat.mul_add,Nat.mul_one]
  apply (Cost.scalar h (fun _ => s)).eq
  intro x i
  simp only [act,Finset.mul_sum,mul_assoc]

end Rate

abbrev splitOpt (I A : Type) : (Option I → A) ≃ A × (I → A) :=
  Equiv.piOptionEquivProd (β:=fun _ : Option I => A)

theorem tensor_cons [Fintype I] (M : Option I → Mat F A A) :
    tensor M = Mat.re (M none ⊠ tensor (fun i => M (some i))) (splitOpt I A) (splitOpt I A) := by
  funext x y
  exact Fintype.prod_option _

theorem Rate.tensor [Fintype I] [DecidableEq I] [Fintype A]
    (M : I → Mat F A A) (h : ∀ i, Rate (M i) c) :
    Rate (Mat.tensor M) (Fintype.card I * c) := by
  refine Fintype.induction_empty_option
    (P:=fun J _ => ∀ [DecidableEq J] (M : J → Mat F A A), (∀ j, Rate (M j) c) →
      Rate (Mat.tensor M) (Fintype.card J*c)) ?_ ?_ ?_ I M h
  · intro I J _ e ih _ M h
    let : Fintype I := Fintype.ofEquiv J e.symm
    classical
    have a := ih (fun i => M (e i)) (fun i => h (e i))
    rw [Fintype.card_congr e.symm]
    apply a.eq (Equiv.arrowCongr e.symm (Equiv.refl A))
    intro x y
    exact Fintype.prod_equiv e.symm _ _ (by intro i; simp)
  · intro _ M h
    classical
    rw [Fintype.card_pempty,Nat.zero_mul]
    have he : Mat.tensor M = Mat.idm F (PEmpty → A) := by
      funext x y
      simp [Mat.tensor,Mat.idm,Subsingleton.elim y x]
    rw [he]
    exact Rate.idm _ _
  · intro I _ ih _ M h
    classical
    rw [tensor_cons, Fintype.card_option, Nat.succ_mul,Nat.add_comm]
    exact ((h none).kron (ih (fun i => M (some i)) (fun i => h (some i)))).re (splitOpt I A)

theorem Rate.power [Fintype I] [DecidableEq I] [Fintype A]
    {M : Mat F A A} (h : Rate M c) : Rate (Mat.power I M) (Fintype.card I*c) :=
  Rate.tensor _ (fun _ => h)

end Fast
