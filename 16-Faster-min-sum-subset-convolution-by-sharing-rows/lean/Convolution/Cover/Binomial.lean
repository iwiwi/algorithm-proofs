module

public import Convolution.Probe

@[expose] public section
set_option autoImplicit false

/-! The binomial coefficient counts masks. The factorial identity below
will also give its uniform polynomial-time implementation. -/

namespace MSSC

def binom (n k : Nat) := (layer n k).length

def fac (n : Nat) := ((List.range n).map (fun x => x + 1)).prod

theorem fac_zero : fac 0 = 1 := rfl

theorem fac_succ (n : Nat) : fac (n+1) = fac n * (n+1) := by
  simp [fac,List.range_succ]

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => rw [fac_succ]; exact Nat.mul_pos ih (Nat.succ_pos _)

theorem binom_sum (n k : Nat) :
    binom n k = mass (cube n) (fun s => if pop s = k then 1 else 0) := by
  rw [binom,← Nat.mul_one (layer n k).length,← mass_const,layer,mass_filter]
  simp only [decide_eq_true_eq]

theorem binom_step (n k : Nat) :
    binom (n+1) (k+1) = binom n (k+1) + binom n k := by
  simp only [binom_sum,cube_succ,mass_append,mass_map,pop_f,pop_t,Nat.succ.injEq]
  rfl

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [binom_sum,cube_succ,mass_append,mass_map,pop_f,pop_t,Nat.succ_ne_zero,
      ↓reduceIte,mass_zero,Nat.add_zero] at *
    exact ih

theorem binom_empty {n k : Nat} (h : n < k) : binom n k = 0 := by
  rw [binom_sum]
  apply mass_vanish
  intro s hs
  rw [ite_eq_right]
  have := mem_cube.mp hs
  have := pop_le s
  omega

theorem binom_full (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [binom_step,binom_empty (Nat.lt_succ_self _),Nat.zero_add,ih]

theorem binom_le (n k : Nat) : binom n k ≤ 2^n := layer_le ..

theorem binom_fac {n k : Nat} (h : k ≤ n) :
    binom n k * (fac k * fac (n-k)) = fac n := by
  induction n generalizing k with
  | zero => have he : k = 0 := by omega
            rw [he]; decide
  | succ n ih =>
    by_cases he : k = n+1
    · simp [he,binom_full,fac_zero]
    cases k with
    | zero => simp [binom_zero,fac_zero]
    | succ k =>
      have h₁ := ih (show k+1 ≤ n by omega)
      have h₂ := ih (show k ≤ n by omega)
      rw [binom_step,Nat.add_sub_add_right,Nat.add_mul,fac_succ n]
      calc
        _ = (binom n (k+1) * (fac (k+1)*fac (n-(k+1))))*(n-k) +
            (binom n k * (fac k*fac (n-k)))*(k+1) := by
              have hh : fac (n-k) = fac (n-(k+1)) * (n-k) := by
                simpa only [show n-(k+1)+1=n-k by omega] using fac_succ (n-(k+1))
              rw [hh,fac_succ k]
              ac_rfl
        _ = _ := by rw [h₁,h₂,← Nat.mul_add,show n-k+(k+1)=n+1 by omega]

theorem binom_pos {n k : Nat} (h : k ≤ n) : 0 < binom n k := by
  apply Nat.pos_of_ne_zero
  intro hn
  have e := binom_fac h
  rw [hn,Nat.zero_mul] at e
  have := fac_pos n
  omega

theorem binom_ratio {n k : Nat} (h : k < n) :
    binom n (k+1) * (k+1) = binom n k * (n-k) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fac_pos k) (fac_pos (n-(k+1))))
  have hf : fac (n-k) = fac (n-(k+1)) * (n-k) := by
    simpa only [show n-(k+1)+1=n-k by omega] using fac_succ (n-(k+1))
  calc
    _ = binom n (k+1) * (fac (k+1)*fac (n-(k+1))) := by rw [fac_succ]; ac_rfl
    _ = _ := by rw [binom_fac h,← binom_fac (Nat.le_of_lt h),hf]; ac_rfl

def termWeight (n a b k : Nat) := binom n k * (a^(n-k) * b^k)

theorem termWeight_sum (n a b : Nat) :
    mass (List.range (n+1)) (termWeight n a b) = (a+b)^n := by
  have h (k : Nat) : termWeight n a b k =
      mass (cube n) (fun x => if pop x = k then a^(n-pop x)*b^pop x else 0) := by
    rw [termWeight,binom,← mass_const,layer,mass_filter]
    apply mass_congr
    intro x _
    simp only [decide_eq_true_eq]
    split <;> simp_all
  rw [show termWeight n a b = fun k => _ from funext h,mass_swap,← cube_weight]
  apply mass_congr
  intro x hx
  have hh : pop x ∈ List.range (n+1) := by
    have := mem_cube.mp hx
    have := pop_le x
    exact List.mem_range.mpr (by omega)
  rw [mass_single List.nodup_range hh]
  · simp
  · intro k _ ne; simp [Ne.symm ne]

theorem binom_term (n a b k : Nat) :
    binom n k * (a^(n-k) * b^k) ≤ (a+b)^n := by
  by_cases h : k ≤ n
  · rw [← termWeight_sum]
    exact mass_mem_le (List.mem_range.mpr (Nat.lt_succ_of_le h)) (termWeight n a b)
  · simp [binom_empty (Nat.lt_of_not_ge h)]

end MSSC
