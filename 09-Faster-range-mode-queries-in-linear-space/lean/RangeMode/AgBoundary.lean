module

public import RangeMode.AgContourRead

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def trunc (x d : Nat) := x/d*d

theorem trunc_next (x d : Nat) (hd : 0<d) :
    (if x<trunc x (2*d)+d then trunc x (2*d) else trunc x (2*d)+d) = trunc x d := by
  let k := x/(2*d)
  have hlo := Nat.div_mul_le_self x (2*d)
  have hhi := Nat.lt_mul_div_succ x (Nat.mul_pos (by decide : 0<2) hd)
  rw [Nat.mul_comm,Nat.succ_mul] at hhi
  change k*(2*d)≤x at hlo
  change x<k*(2*d)+2*d at hhi
  change (if x<k*(2*d)+d then k*(2*d) else k*(2*d)+d)=x/d*d
  split
  · rw [Nat.div_eq_of_lt_le (k:=k*2) (by rw [Nat.mul_assoc]; exact hlo)
      (by rw [Nat.succ_mul,Nat.mul_assoc]; assumption),Nat.mul_assoc]
  rw [Nat.div_eq_of_lt_le (k:=k*2+1) (by rw [Nat.succ_mul,Nat.mul_assoc]; omega)
    (by rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_assoc]; omega),Nat.succ_mul (k*2),Nat.mul_assoc]

variable {I : Type} {e : Env I} {n x : I → Nat}

theorem binary (he : Room e) (hn : Know e n) (hw : Word e (fun i => 2^(n i+1)))
    (hx : ∀ i, x i ≤ 2^n i)
    (test : ∀ {J : Type} {g : Env J} {f : J → I} {y : J → Nat}, Refines e g f →
      Know g y → (∀ i, 0<y i) → Flag g (fun i => decide (x (f i)<y i))) :
    Eval e x (fun i => n i+1) := by
  let a i j := trunc (x i) (2^(n i+1-j))
  have hn' := hn.add he.one (hw.le fun _ => Nat.le_of_lt Nat.lt_two_pow_self)
  have h₀ : Know e (fun i => a i 0) := by
    apply (Know.zero _).congr
    intro i
    have ht : x i<2^(n i+1) := Nat.lt_of_le_of_lt (hx i)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    simp [a,trunc,Nat.div_eq_of_lt ht]
  have h : Eval e (fun i => a i (n i+1)) (fun i => steps (n i+1) 0) := by
    apply sweep (t:=fun _ => 0) he hn' h₀
    intro J g f j hf hj hi ha
    have hu := hw.pull hf
    have hd := ((hn.pull hf).sub hj).pow (hu.le fun i =>
      Nat.pow_le_pow_right (by decide) (by omega))
    have hv : Word g (fun i => a (f i) (j i)+2^(n (f i)-j i)) := by
      apply hu.le
      intro i
      have hl : a (f i) (j i)≤2^n (f i) :=
        Nat.le_trans (Nat.div_mul_le_self ..) (hx _)
      have ht : 2^(n (f i)-j i)≤2^n (f i) :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      rw [Nat.pow_succ]; omega
    have hc := ha.add hd hv
    apply ((test hf hc (fun _ => Nat.add_pos_right _ (Nat.pow_pos (by decide)))).choose
      ha hc).congr
    intro i
    have hh := hi i
    dsimp only [a]
    simp only [decide_eq_true_eq]
    rw [show n (f i)+1-j i=n (f i)-j i+1 by omega,
      show n (f i)+1-(j i+1)=n (f i)-j i by omega,Nat.pow_succ',
      trunc_next _ _ (Nat.pow_pos (by decide))]
  simpa [a,trunc,steps] using h

end RangeMode.AG
