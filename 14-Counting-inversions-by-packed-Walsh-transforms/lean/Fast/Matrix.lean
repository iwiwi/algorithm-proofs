module

public import Fast.Cost

@[expose] public section
namespace Fast

/-- Matrices are indexed by output, then input. -/
abbrev Mat (F I J : Type) := J → I → F

variable {F I J K L A B : Type} [Field F]

namespace Mat
def act [Fintype I] (M : Mat F I J) (x : I → F) (j : J) := ∑ i, M j i * x i

def idm (F : Type) [Field F] (I : Type) [DecidableEq I] : Mat F I I :=
  fun j i => if i = j then 1 else 0

def diag [DecidableEq I] (v : I → F) : Mat F I I :=
  fun j i => if i = j then v j else 0

def mul [Fintype J] (N : Mat F J K) (M : Mat F I J) : Mat F I K :=
  fun k i => ∑ j, N k j * M j i

def kron (M : Mat F I J) (N : Mat F A B) : Mat F (I × A) (J × B) :=
  fun p q => M p.1 q.1 * N p.2 q.2

def tensor [Fintype I] (M : I → Mat F A B) : Mat F (I → A) (I → B) :=
  fun y x => ∏ i, M i (y i) (x i)

def power (I : Type) [Fintype I] (M : Mat F A B) :
    Mat F (I → A) (I → B) := tensor fun _ => M

def re (M : Mat F I J) (a : A ≃ I) (b : B ≃ J) : Mat F A B :=
  fun v u => M (b v) (a u)

def Costs [Fintype I] (M : Mat F I J) (c : ℕ) := Cost (act M) c

scoped infixl:74 " ⊚ " => Mat.mul
scoped infixr:76 " ⊠ " => Mat.kron

theorem act_mul [Fintype I] [Fintype J] (N : Mat F J K) (M : Mat F I J) (x : I → F) :
    act (N ⊚ M) x = act N (act M x) := by
  funext k
  simp only [act,mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

@[simp] theorem act_id [Fintype I] [DecidableEq I] (x : I → F) :
    act (idm F I) x = x := by
  funext i
  simp [act,idm,ite_mul]

@[simp] theorem act_diag [Fintype I] [DecidableEq I] (v x : I → F) (i : I) :
    act (diag v) x i = v i * x i := by
  simp [act,diag,ite_mul]

theorem act_re [Fintype I] [Fintype A] (M : Mat F I J) (a : A ≃ I) (b : B ≃ J)
    (x : A → F) (v : B) : act (re M a b) x v = act M (fun i => x (a.symm i)) (b v) := by
  apply Fintype.sum_equiv a
  intro u
  simp [re]

theorem act_kron [Fintype I] [Fintype A] (M : Mat F I J) (N : Mat F A B)
    (x : I × A → F) (v : J × B) :
    act (M ⊠ N) x v = act M (fun i => act N (fun a => x (i,a)) v.2) v.1 := by
  simp only [act,kron,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem mul_assoc' [Fintype J] [Fintype K] (U : Mat F K L) (N : Mat F J K) (M : Mat F I J) :
    (U ⊚ N) ⊚ M = U ⊚ (N ⊚ M) := by
  funext i j
  simp only [mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

@[simp] theorem mul_id [Fintype I] [DecidableEq I] (M : Mat F I J) : M ⊚ idm F I = M := by
  funext i j
  simp [idm,mul,mul_ite]

@[simp] theorem id_mul [Fintype J] [DecidableEq J] (M : Mat F I J) : idm F J ⊚ M = M := by
  funext i j
  simp [idm,mul,ite_mul]

theorem mul_diag [Fintype I] [DecidableEq I] (M : Mat F I J) (v : I → F) (j : J) (i : I) :
    (M ⊚ diag v) j i = M j i * v i := by simp [mul,diag,mul_ite]

theorem diag_mul [Fintype J] [DecidableEq J] (M : Mat F I J) (v : J → F) (j : J) (i : I) :
    (diag v ⊚ M) j i = v j * M j i := by simp [mul,diag,ite_mul]

theorem mul_re [Fintype J] [Fintype B] {C : Type} (M : Mat F I J) (N : Mat F J K)
    (a : A ≃ I) (b : B ≃ J) (c : C ≃ K) :
    re N b c ⊚ re M a b = re (N ⊚ M) a c := by
  funext i j
  exact Fintype.sum_equiv b _ _ (by intros; rfl)

theorem mul_kron [Fintype J] [Fintype B] {C : Type} (M : Mat F I J) (N : Mat F J K)
    (M' : Mat F A B) (N' : Mat F B C) :
    (N ⊠ N') ⊚ (M ⊠ M') = (N ⊚ M) ⊠ (N' ⊚ M') := by
  funext i j
  simp only [mul,kron,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro l' _
  ring

theorem tensor_mul [Fintype I] [DecidableEq I] [Fintype B] {C : Type}
    (M : I → Mat F A B) (N : I → Mat F B C) :
    tensor N ⊚ tensor M = tensor fun i => N i ⊚ M i := by
  funext x y
  simp only [tensor,mul,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => N i (x i) b * M i b (y i))).symm

theorem tensor_diag [Fintype I] [DecidableEq I] [DecidableEq A] (v : I → A → F) :
    tensor (fun i => diag (v i)) = diag (fun y => ∏ i, v i (y i)) := by
  funext y x
  by_cases h : x = y
  · subst x; simp [tensor,diag]
  · have hi : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i,hi⟩ := hi
    simp only [tensor,diag,ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem tensor_id (F : Type) [Field F] (I A : Type) [Fintype I] [DecidableEq I] [DecidableEq A] :
    tensor (fun _ : I => idm F A) = idm F (I → A) := by
  change tensor (fun _ : I => diag fun _ : A => (1:F)) = _
  rw [tensor_diag]
  simp; rfl

theorem kron_id (F : Type) [Field F] (I A : Type) [DecidableEq I] [DecidableEq A] :
    idm F I ⊠ idm F A = idm F (I × A) := by
  funext p q
  simp [kron,idm,Prod.ext_iff]
  split <;> simp_all

variable {c d : ℕ}

theorem Costs.more [Fintype I] {M : Mat F I J} (h : Costs M c) (e : c ≤ d) :
    Costs M d := Cost.more h e

theorem Costs.re [Fintype I] [Fintype A] {M : Mat F I J}
    (h : Costs M c) (a : A ≃ I) (b : B ≃ J) : Costs (Mat.re M a b) c := by
  apply ((Cost.pre h a.symm).post b).eq
  intro x v
  exact (act_re M a b x v).symm

theorem Costs.mul [Fintype I] [Fintype J] {M : Mat F I J} {N : Mat F J K}
    (h : Costs M c) (g : Costs N d) : Costs (N ⊚ M) (c+d) := by
  apply (Cost.comp h g).eq
  intro x i
  rw [act_mul]

theorem Costs.kron [Fintype I] [Fintype A] [Fintype B] {M : Mat F I J} {N : Mat F A B}
    (h : Costs M c) (g : Costs N d) :
    Costs (M ⊠ N) (Fintype.card I*d + Fintype.card B*c) := by
  have h1 := Cost.batch (K:=I) g
  have h2 := Cost.slices h (fun (b : B) i => (i,b)) (@Prod.snd J B) Prod.fst
  apply (h1.comp h2).eq
  intro x y
  exact (act_kron M N x y).symm

end Mat
end Fast
