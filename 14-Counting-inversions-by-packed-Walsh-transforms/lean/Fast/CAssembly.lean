module

public import Fast.CDouble

@[expose] public section
namespace Fast.Cascade
open Mat

set_option synthInstance.maxSize 512
variable {F I J V D X Y C : Type} [Field F] [Fintype C] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq D] in
theorem full_identity (d : V → Direction D) (b : J → F) :
    full I d (idm F V) b = idm F V ⊠ wave I b ⊠ power D (axisH F I) := by
  funext ⟨w,i⟩ ⟨v,k⟩
  by_cases e : v = w
  · subst v
    simp only [full,packet,blend,idm,ite_true,mul_one,block_stage,kron,one_mul,
      wave,Finset.sum_mul,mul_assoc]
  simp [full,packet,blend,idm,kron,e]

theorem assemble_pair (h2 : (2:F) ≠ 0) (d : V → Direction D) (b : J → F)
    (L : Mat F V V) (a : C → Mat F V V)
    (h : ∀ w v, L w v + ∑ k, a k w v = idm F V w v) :
    full I d L b ⊚ flipAll F I V J D +
      (fun x y => ∑ k, (full I d (a k) b ⊚ flipAll F I V J D) x y) =
      idm F V ⊠ wave I b ⊠ idm F (D → Axis I) := by
  have e : full I d L b + (fun x y => ∑ k, full I d (a k) b x y) =
      full I d (idm F V) b := by
    apply mat_ext
    intro x
    have u (i : V × Grid I J D) :
        act (full I d L b + fun x y => ∑ k, full I d (a k) b x y) x i =
        act (full I d L b) x i + ∑ k, act (full I d (a k) b) x i := by
      simp only [act,Pi.add_apply,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
      rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ (α:=C))]
    have he : (fun w v => L w v + ∑ k, a k w v) = idm F V := funext fun w => funext (h w)
    funext i
    rw [u]
    simp only [full_act,← pencil_sum,← pencil_add,he]
  have eq : (full I d L b + fun x y => ∑ k, full I d (a k) b x y) ⊚ flipAll F I V J D =
      full I d L b ⊚ flipAll F I V J D +
        (fun x y => ∑ k, (full I d (a k) b ⊚ flipAll F I V J D) x y) := by
    funext i j
    simp only [mul,Pi.add_apply,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ (α:=C))]
  rw [← eq,e,full_identity,flipAll,allAux,mul_kron,mul_kron,id_mul,mul_id,power_square h2]

def turn (V X Y : Type) : (V × Y) × X ≃ V × X × Y where
  toFun t := (t.1.1,t.2,t.1.2)
  invFun t := ((t.1,t.2.2),t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype V] [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem turn_rest (Z : Mat F Y Y) :
    re (idm F V ⊠ idm F X ⊠ Z) (turn V X Y) (turn V X Y) =
      (idm F V ⊠ Z) ⊠ idm F X := by
  funext i j
  simp only [re,kron,turn,Equiv.coe_fn_mk]
  ring

omit [Fintype V] [Fintype X] [DecidableEq X] [Fintype Y] in
theorem turn_main (M : Mat F X X) :
    re (idm F V ⊠ M ⊠ idm F Y) (turn V X Y) (turn V X Y) =
      idm F (V × Y) ⊠ M := by
  rw [← kron_id]
  funext i j
  simp only [re,kron,turn,Equiv.coe_fn_mk]
  ring

variable {R W : Type} [Fintype R] [Fintype W] {T : Mat F R W} {c g : ℕ}

theorem turn_pair {L G : Mat F (V × X × Y) (V × X × Y)} {M : Mat F X X}
    {Z : Mat F Y Y} (hz : Z ⊚ Z = idm F Y)
    (h : L ⊚ (idm F V ⊠ idm F X ⊠ Z) + G = idm F V ⊠ M ⊠ idm F Y)
    (hl : Encoded T L c) (hg : Encoded T G g) :
    Encoded (double T (idm F V ⊠ Z)) M (c+g+1) := by
  let e := turn V X Y
  refine paired (by rw [mul_kron,hz,id_mul,kron_id]) ?_ (hl.re e) (hg.re e)
  rw [← turn_rest,mul_re,← turn_main]
  exact congrArg (fun m => re m e e) h

end Fast.Cascade
