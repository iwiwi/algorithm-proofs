module

public import RangeMode.CrossFloors

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Floors

/-- Evaluate a nonnegative floor sum with Euclidean descent.
The capacity argument is only a bound on stack depth. -/
def evaluate : Nat → Nat → Nat → Nat → Nat → Work Nat
  | 0,_,_,_,_ => ⟨0,1⟩
  | s+1,n,m,a,b =>
    let p := a%m
    let q := b%m
    let base := bias n m a b
    if p = 0 then ⟨base,64⟩
    else
      let h := high n m p q
      let z := evaluate s h p m (intercept m p q)
      ⟨n*h-z.val+base,64+z.time⟩

theorem evaluate_time (s n m a b : Nat) : (evaluate s n m a b).time ≤ 64*s+1 := by
  induction s generalizing n m a b with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    simp only [evaluate]
    split <;> dsimp only
    · omega
    · have := ih (high n m (a%m) (b%m)) (a%m) m (intercept m (a%m) (b%m))
      omega

theorem step {s m : Nat} (hm : 0 < m) (n a b : Nat)
    (ih : 0 < a%m → ∀ n b, (evaluate s n (a%m) m b).val = sum n (a%m) m b) :
    (evaluate (s+1) n m a b).val = sum n m a b := by
  simp only [evaluate]
  have hq := Nat.mod_lt b hm
  rw [reduce hm n a b]
  split
  · rename_i hp
    simp only [hp,sum,Nat.zero_mul,Nat.zero_add,Nat.div_eq_of_lt hq,total_const,Nat.mul_zero]
  · rename_i hp
    have ha : 0 < a%m := by omega
    rw [ih ha]
    have hh := flip (n := n) hm ha hq
    dsimp only at hh ⊢
    omega

theorem halves {m p : Nat} (hp : 0 < p) (hh : p < m) : 2*(m%p) < m := by
  by_cases h : 2*p ≤ m
  · have := Nat.mod_lt m hp; omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hh),Nat.mod_eq_of_lt (by omega)]
    omega

theorem evaluate_ok {r m : Nat} (hm : 0 < m) (hr : m < 2^r) (n a b : Nat) :
    (evaluate (r*2) n m a b).val = sum n m a b := by
  induction r generalizing m n a b with
  | zero => simp at hr; omega
  | succ r ih =>
    rw [Nat.succ_mul]
    apply step hm
    intro hp n b
    apply step hp
    intro hp' n b
    have he := halves hp (Nat.mod_lt a hm)
    rw [Nat.pow_succ'] at hr
    exact ih hp' (by omega) n (a%m) b

def count (C R d o n : Nat) : Work Nat :=
  if d = 0 then ⟨0,8⟩
  else
    let M := C*R
    let r := M.log2+1
    let p := evaluate (r*2) n M d (o*d+3*C)
    let q := evaluate (r*2) n M d (o*d+3*C+(M-6*C))
    ⟨p.val+n-q.val,32+p.time+q.time⟩

theorem count_cost (C R d o n : Nat) :
    (count C R d o n).time ≤ 300*((C*R).log2+1) := by
  have h := evaluate_time (((C*R).log2+1)*2) n (C*R) d (o*d+3*C)
  have h' := evaluate_time (((C*R).log2+1)*2) n (C*R) d (o*d+3*C+(C*R-6*C))
  simp only [count]; split <;> dsimp only <;> omega

theorem count_ok {C R : Nat} (hc : 0 < C) (hr : 8 ≤ R) (d o n : Nat) :
    (count C R d o n).val = total n (fun i => bit (arcEvent C R d (o+i))) := by
  simp only [count]
  split
  · rename_i h
    simp [h,arcEvent,bit,total_const]
  · rename_i hd
    have hm : 0 < C*R := Nat.mul_pos hc (by omega)
    have ht : C*R < 2^((C*R).log2+1) := Nat.lt_log2_self
    rw [evaluate_ok hm ht,evaluate_ok hm ht]
    have he (i : Nat) (_ : i < n) :
        bit (arcEvent C R d (o+i))+(d*i+(o*d+3*C+(C*R-6*C)))/(C*R) =
          (d*i+(o*d+3*C))/(C*R)+1 := by
      have h := arc_floor (z := o+i) (d := d) hc hr (by omega)
      rw [Nat.add_mul,Nat.mul_comm i,Nat.add_comm (o*d),Nat.add_assoc,Nat.add_assoc] at h
      simpa only [Nat.add_assoc] using h
    have hh := total_congr he
    rw [total_add,total_add,total_const,Nat.mul_one] at hh
    dsimp only [sum]; omega

end Floors

end RangeMode.Cross
