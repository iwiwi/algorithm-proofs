module

public import Fast.CPacket

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F V X R W : Type} [Field F]

abbrev Cells (F V X : Type) := V → V → Mat F X X

def blocks (a : Mat F V V) (M : Cells F V X) : Mat F (V × X) (V × X) :=
  fun i j => a i.1 j.1 * M i.1 j.1 i.2 j.2

variable [Fintype V] [DecidableEq V] [Fintype X] [Fintype R] [Fintype W]
  {T : Mat F R W} {M N : Cells F V X} {b c : ℕ}

/-- Every block can be given its own scalar before building a circuit. -/
def Flexible (T : Mat F R W) (M : Cells F V X) (c : ℕ) :=
  ∀ a : Mat F V V, Encoded T (blocks a M) c

namespace Flexible

omit [DecidableEq V] in
theorem more (h : Flexible T M c) (he : c ≤ b) : Flexible T M b :=
  fun a => (h a).more he

omit [DecidableEq V] in
theorem take (h : Flexible T M c) : Encoded T (blocks (fun _ _ => 1) M) c :=
  h _

omit [DecidableEq V] in
theorem mix (h : Flexible T M c) (g : Flexible T N b) (a d : Mat F V V) :
    Flexible T (fun w v i j => a w v*M w v i j + d w v*N w v i j) (c+b+1) := by
  intro t
  have e := (h (fun w v => t w v*a w v)).add (g (fun w v => t w v*d w v))
  unfold blocks at e ⊢
  simp only [Pi.add_def,mul_add,mul_assoc] at e ⊢
  exact e

end Flexible

def bracket (A M : Mat F X X) : Mat F X X := (A ⊚ M) - (M ⊚ A)

theorem blocks_left (a : Mat F V V) (A : Mat F X X) (M : Cells F V X) :
    idm F V ⊠ A ⊚ blocks a M = blocks a (fun w v => A ⊚ M w v) := by
  apply cell_congr
  intro w v
  rw [cell_left]
  funext i j
  simp only [mul,cell,blocks,Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun _ => by ring

theorem blocks_right (a : Mat F V V) (A : Mat F X X) (M : Cells F V X) :
    blocks a M ⊚ idm F V ⊠ A = blocks a (fun w v => M w v ⊚ A) := by
  apply cell_congr
  intro w v
  rw [cell_right]
  funext i j
  simp only [mul,cell,blocks,Finset.mul_sum,mul_assoc]

theorem Flexible.ad (h : Flexible T M c) {A : Mat F X X} (g : Encoded T A b) :
    Flexible T (fun w v => bracket A (M w v)) (2*(c+b)+1) := by
  intro t
  have hc := ((h t).mul g.many).mix (g.many.mul (h t)) 1 (-1)
  rw [blocks_left,blocks_right] at hc
  unfold blocks at hc ⊢
  simp only [bracket,Pi.sub_apply,one_mul,neg_mul,sub_eq_add_neg,mul_add,mul_neg] at hc ⊢
  apply hc.more
  omega

variable [DecidableEq X]

theorem twice (h2 : (2:F) ≠ 0) {A : Mat F X X} (hh : A ⊚ A = idm F X)
    (M : Mat F X X) :
    (fun i j => (1:F)*M i j + (-(2:F)⁻¹)*bracket A (bracket A M) i j) = A ⊚ M ⊚ A := by
  have left : A ⊚ bracket A M = M - A ⊚ M ⊚ A := by
    have e : A ⊚ bracket A M = A ⊚ (A ⊚ M) - A ⊚ (M ⊚ A) := by
      funext i j
      simp only [mul,bracket,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [e,← mul_assoc',hh,id_mul,mul_assoc']
  have right : bracket A M ⊚ A = A ⊚ M ⊚ A - M := by
    have e : bracket A M ⊚ A = A ⊚ M ⊚ A - M ⊚ A ⊚ A := by
      funext i j
      simp only [mul,bracket,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [e,mul_assoc' M,hh,mul_id]
  funext i j
  rw [bracket,left,right]
  simp only [Pi.sub_apply]
  apply mul_left_cancel₀ h2
  rw [mul_add,← mul_assoc (2:F) (-_),mul_neg,mul_inv_cancel₀ h2]
  ring

end Fast.Cascade
