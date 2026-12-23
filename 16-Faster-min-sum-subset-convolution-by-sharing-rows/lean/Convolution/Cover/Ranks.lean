module

public import Convolution.Cover.Profile

@[expose] public section
set_option autoImplicit false

/-! Exact sizes of the three restricted lists. -/

namespace MSSC

def rankHit (x i : Nat) := hit (x=i)
@[simp] theorem rankHit_succ (x i : Nat) : rankHit (x+1) (i+1) = rankHit x i := by simp [rankHit,hit]
@[simp] theorem rankHit_zero (x : Nat) : rankHit (x+1) 0 = 0 := by simp [rankHit]
@[simp] theorem rankHit_one (i : Nat) : rankHit 0 (i+1) = 0 := by simp [rankHit]

def cuts (s : Mask) (i : Nat) := (splits s).filter fun u => decide (pop u.1=i)
def chosen (d k i : Nat) := (parts d k).filter fun u => decide (pop u.1=i)

theorem cuts_card (s : Mask) (i : Nat) : (cuts s i).length = binom (pop s) i := by
  suffices e : mass (splits s) (fun u => rankHit (pop u.1) i) = binom (pop s) i by
    rw [cuts,← Nat.mul_one (List.length _),← mass_const,mass_filter,← e]
    simp [rankHit,hit]
  induction s generalizing i with
  | nil =>
    cases i
    · rfl
    · simp [splits,binom_empty (Nat.succ_pos _)]
  | cons a s ih =>
    cases a
    · simpa [splits,color] using ih i
    · cases i with
      | zero =>
        simp [splits,color,ih,binom_zero]
      | succ i =>
        simp only [splits,mass_append,mass_map,color,pop_t,pop_f,binom_step]
        simp only [rankHit_succ]
        rw [ih,ih,Nat.add_comm]

theorem chosen_card (d k i : Nat) : (chosen d k i).length = binom d k * binom k i := by
  rw [chosen,parts,List.filter_flatMap,length_bind,binom,← mass_const]
  exact mass_congr fun s hs => (cuts_card s i).trans (by rw [(mem_layer.mp hs).2])

theorem chosen_parts {u : Pair} {d k i : Nat} (h : u ∈ chosen d k i) : u ∈ parts d k :=
  (List.mem_filter.mp h).1

theorem chosen_le (d k i : Nat) : (chosen d k i).length ≤ (parts d k).length :=
  List.length_filter_le ..

theorem useful_card (m b : Nat) : (useful m b).length = binom m b * 2^(m-b) := by
  suffices e : mass (rows m) (fun r => rankHit (pop r.2) b) = binom m b * 2^(m-b) by
    rw [useful,← Nat.mul_one (List.length _),← mass_const,mass_filter,← e]
    simp [rankHit,hit,broad]
  induction m generalizing b with
  | zero =>
    cases b
    · rfl
    · simp [rows_zero,binom_empty (Nat.succ_pos _)]
  | succ m ih =>
    rw [mass_rows_succ]
    simp only [color,pop_f,pop_t,mass_add,ih]
    cases b with
    | zero =>
      simp [binom_zero,Nat.pow_succ,Nat.mul_two]
    | succ b =>
      simp only [rankHit_succ]
      rw [ih,binom_step,Nat.add_mul,Nat.add_sub_add_right]
      by_cases h : m < b+1
      · simp [binom_empty h]
      · rw [show m-b=m-(b+1)+1 by omega,Nat.pow_succ,Nat.mul_two,Nat.mul_add]
        simp only [Nat.mul_add]; omega

end MSSC
