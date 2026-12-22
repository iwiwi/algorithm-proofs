module

public import RangeMode.CrossResult

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Floors

def sum (n m a b : Nat) := total n (fun i => (a*i+b)/m)

theorem initial (n k : Nat) :
    total n (fun i => bit (decide (i < k))) = min n k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    simp only [bit,decide_eq_true_eq]
    split <;> omega

theorem terminal {n k : Nat} (h : k ≤ n) :
    total n (fun i => bit (decide (k ≤ i))) + k = n := by
  have he : total n (fun i => bit (decide (k ≤ i)) + bit (decide (i < k))) =
      total n (fun _ => 1) := by
    apply total_congr
    intro i _
    simp only [bit,decide_eq_true_eq]
    split <;> split <;> omega
  rw [total_add,initial,Nat.min_eq_right h,total_const,Nat.mul_one] at he
  exact he

theorem triangle (n : Nat) : total n id = (n*(n-1))/2 := by
  have h : total n id * 2 = n*(n-1) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [total,Nat.add_mul,ih,Nat.add_sub_cancel,id_eq,Nat.succ_mul]
      have hh : k*(k-1)+k = k*k := by
        cases k with
        | zero => rfl
        | succ k => rw [Nat.add_sub_cancel,Nat.mul_succ (k+1) k]
      omega
  rw [← h,Nat.mul_div_cancel _ (by decide)]

def bias (n m a b : Nat) := (a/m)*(n*(n-1)/2)+n*(b/m)

theorem reduce {m : Nat} (hm : 0 < m) (n a b : Nat) :
    sum n m a b = sum n m (a%m) (b%m) + bias n m a b := by
  have he (i : Nat) :
      (a*i+b)/m = (a%m*i+b%m)/m + (a/m*id i+b/m) := by
    have h : a*i+b = (a%m*i+b%m)+m*(a/m*i+b/m) := by
      have hv := congrArg (fun x => x*i) (Nat.mod_add_div a m)
      simp only [Nat.add_mul,Nat.mul_assoc] at hv
      have := Nat.mod_add_div b m
      rw [Nat.mul_add]
      omega
    rw [h,Nat.add_mul_div_left _ _ hm]; rfl
  unfold sum bias
  simp only [he,total_add,total_const,total_scale,triangle]

def high (n m a b : Nat) := (a*(n-1)+b)/m
def intercept (m a b : Nat) := m-b+a-1

theorem flip_iff {m a b : Nat} (hm : 0 < m) (ha : 0 < a) (hb : b < m) (i j : Nat) :
    j < (a*i+b)/m ↔ (m*j+intercept m a b)/a ≤ i := by
  have h : j < (a*i+b)/m ↔ (j+1)*m ≤ a*i+b := Nat.le_div_iff_mul_le hm
  have h' : (m*j+intercept m a b)/a ≤ i ↔ m*j+intercept m a b < (i+1)*a :=
    Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul ha)
  rw [h,h',Nat.succ_mul,Nat.succ_mul,Nat.mul_comm j,Nat.mul_comm i]
  unfold intercept; omega

theorem flip {n m a b : Nat} (hm : 0 < m) (ha : 0 < a) (hb : b < m) :
    let h := high n m a b
    sum n m a b + sum h a m (intercept m a b) = n*h := by
  intro h
  have hh : sum n m a b = total n (fun i => total h (fun j =>
      bit (decide (j < (a*i+b)/m)))) := by
    apply total_congr
    intro i hi
    rw [initial,Nat.min_eq_right]
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) _)
  rw [hh,total_flip,sum,← total_add,Nat.mul_comm n,← total_const]
  apply total_congr
  intro j hj
  have hu : (m*j+intercept m a b)/a ≤ n :=
    Nat.le_trans ((flip_iff hm ha hb (n-1) j).mp hj) (by omega)
  simp only [flip_iff hm ha hb]
  exact terminal hu

end Floors

end RangeMode.Cross
