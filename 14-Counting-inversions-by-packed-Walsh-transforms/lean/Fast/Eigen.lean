module

public import Fast.Walsh
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Fast
open Mat

variable {F I J A : Type} [Field F]

/-- A linear map consisting of two selected and scaled wires at each index. -/
def pairMap [DecidableEq I] (a b : J → F) (l r : J → I) : Mat F I J :=
  fun j i => (if l j = i then a j else 0) + (if r j = i then b j else 0)

theorem pairMap_act [Fintype I] [DecidableEq I] (a b : J → F)
    (l r : J → I) (x : I → F) (j : J) :
    act (pairMap a b l r) x j = a j*x (l j) + b j*x (r j) := by
  simp [pairMap,act,add_mul,Finset.sum_add_distrib,ite_mul]

theorem rate_pairMap [Fintype I] [DecidableEq I] (a b : I → F) (l r : I → I) :
    Rate (pairMap a b l r) 1 := by
  rw [Rate,Nat.mul_one]
  exact (Cost.two a b l r).eq (fun x i => (pairMap_act _ _ _ _ x i).symm)

theorem mat_ext [Fintype I] {M N : Mat F I J} (e : ∀ x, act M x = act N x) : M = N := by
  classical
  funext j i
  simpa [act,mul_ite] using congrFun (e fun u => if u=i then 1 else 0) j

/-- A chosen sign on each two-element orbit of the swap, with positive sign
on its fixed points. The ordering is used only to show a circuit exists. -/
noncomputable def orientation [Fintype A] (t : A × A) : Bit :=
  if Fintype.equivFin A t.1 ≤ Fintype.equivFin A t.2 then 0 else 1

theorem orientation_self [Fintype A] (a : A) : orientation (a,a) = 0 := by simp [orientation]

theorem orientation_swap [Fintype A] {t : A × A} (h : t.1 ≠ t.2) :
    orientation t.swap = orientation t + 1 := by
  have he : Fintype.equivFin A t.1 ≠ Fintype.equivFin A t.2 :=
    fun u => h ((Fintype.equivFin _).injective u)
  simp only [orientation,Prod.fst_swap,Prod.snd_swap]
  split <;> split <;> first | omega | simp

section Change

variable [Fintype A] [DecidableEq A]

noncomputable def mix (F A : Type) [Field F] [Fintype A] [DecidableEq A] :
    Mat F (A × A) (A × A) :=
  pairMap (fun _ => 1) (fun t => if t.1 = t.2 then 0 else chi F (orientation t)) id Prod.swap

noncomputable def unmix (F A : Type) [Field F] [Fintype A] [DecidableEq A] :
    Mat F (A × A) (A × A) :=
  pairMap (fun t => if t.1 = t.2 then 1 else 2⁻¹)
    (fun t => if t.1 = t.2 then 0 else -(2⁻¹) * chi F (orientation t)) id Prod.swap

theorem mix_act (x : A × A → F) (t : A × A) :
    act (mix F A) x t =
    x t + (if t.1 = t.2 then 0 else chi F (orientation t))*x t.swap := by
  rw [mix,pairMap_act,one_mul]; rfl

theorem unmix_mix (h : (2:F) ≠ 0) :
    unmix F A ⊚ mix F A = Mat.idm F (A × A) := by
  apply mat_ext
  intro x
  rw [act_mul,act_id]
  funext t
  rw [unmix,pairMap_act,mix_act,mix_act]
  simp only [id_eq,Prod.swap_swap,Prod.fst_swap,Prod.snd_swap]
  by_cases he : t.1 = t.2
  · simp [he]
  simp only [ite_eq_right he,ite_eq_right (Ne.symm he),orientation_swap he,chi_add,chi_one]
  have h1 := chi_sq (F:=F) (orientation t)
  have h2 := inv_mul_cancel₀ h
  linear_combination ((2:F)⁻¹ * x t) * h1 + x t * h2

theorem mix_eigen (x y : A × A → F) (ph : A × A → Bit)
    (hph : ∀ t, ph t.swap = ph t) (hy : ∀ t, y t = chi F (ph t) * x t.swap) (t : A × A) :
    act (mix F A) y t = chi F (ph t + orientation t) * act (mix F A) x t := by
  rw [mix_act,mix_act,hy,hy,hph,Prod.swap_swap,chi_add]
  rcases t with ⟨a,b⟩
  by_cases he : a = b
  · subst b
    simp [orientation_self]
  simp only [ite_eq_right he]
  have h := chi_sq (F:=F) (orientation (a,b))
  linear_combination (-chi F (ph (a,b))*x (a,b).swap)*h

end Change
end Fast
