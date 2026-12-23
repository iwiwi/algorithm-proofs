module

public import Convolution.Chunks.Quota

@[expose] public section
set_option autoImplicit false

/-! Adaptive output prefixes. Every split conserves the weight of a
prefix and sends at least a third of it to each child. -/

namespace MSSC.Chunks

def weight (n : Nat) (s : Mask) := 2^pop s * 3^(n-s.length)

def branch (n : Nat) (s : Mask) :=
  if weight n s ≤ quota n then [s] else [s++[false],s++[true]]

def frontier (n : Nat) : Nat → List Mask
  | 0 => [[]]
  | i+1 => (frontier n i).flatMap (branch n)

variable {n i : Nat} {s : Mask}

theorem terminal (h : s.length=n) : weight n s ≤ quota n := by
  rw [weight,h,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  apply Nat.le_trans _ (quota_min n)
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (pop_le _) (Nat.le_of_eq h))

theorem fork (h : s.length < n) :
    weight n s = 3 * weight n (s++[false]) ∧
    weight n (s++[true]) = 2 * weight n (s++[false]) := by
  simp only [weight,List.length_append,List.length_cons,List.length_nil,pop_append,pop_f,pop_t,
    pop_nil,Nat.add_zero,Nat.zero_add,Nat.pow_succ]
  constructor
  · rw [show n-s.length=n-(s.length+1)+1 by omega,Nat.pow_succ]
    ac_rfl
  · ac_rfl

theorem live (hs : s ∈ frontier n i) :
    s.length ≤ n ∧ quota n ≤ 3 * weight n s ∧ (weight n s ≤ quota n ∨ s.length = i) := by
  induction i generalizing s with
  | zero =>
    have e : s = [] := List.mem_singleton.mp hs
    subst s
    simp [weight]
    have := quota_max n
    omega
  | succ i ih =>
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hs
    obtain ⟨ha,hb,hc⟩ := ih hu
    unfold branch at hv
    split at hv
    · rename_i h
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨ha,hb,Or.inl h⟩
    · rename_i h
      have hx : u.length < n := Nat.lt_of_le_of_ne ha fun e => h (terminal e)
      have := fork hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem conserved (h : s.length ≤ n) : mass (branch n s) (weight n) = weight n s := by
  unfold branch
  split
  · simp
  · rename_i hv
    have := fork (Nat.lt_of_le_of_ne h fun e => hv (terminal e))
    simp only [mass_cons,mass_nil]; omega

theorem load_total (n i : Nat) : mass (frontier n i) (weight n) = 3^n := by
  induction i with
  | zero => simp [frontier,weight]
  | succ i ih =>
    rw [frontier,mass_flatMap,← ih]
    exact mass_congr fun _ hs => conserved (live hs).1

theorem final (hs : s ∈ frontier n n) : weight n s ≤ quota n :=
  (live hs).2.2.elim id terminal

theorem volume (n i : Nat) : (frontier n i).length * quota n ≤ 3*3^n := by
  rw [← mass_const,← load_total n i,← mass_mul_left]
  exact mass_le fun _ hs => (live hs).2.1

theorem count (n i : Nat) : (frontier n i).length ≤ (pace n+1) * 3^11 := by
  apply Nat.le_of_mul_le_mul_right _ (quota_pos n)
  apply Nat.le_trans (volume n i)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (quota_rate n))
  exact Nat.le_of_eq (by rw [Nat.pow_succ 3 10]; ac_rfl)

def part (x : Input) (s : Mask) :=
  (cube (x.n-s.length)).map fun t => x.solve (s++t)

theorem pieces (x : Input) (h : s.length ≤ x.n) :
    (branch x.n s).flatMap (part x) = part x s := by
  unfold branch
  split
  · simp
  · rename_i e
    have ht := Nat.lt_of_le_of_ne h fun z => e (terminal z)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,part,
      List.length_append,List.length_cons,List.length_nil]
    rw [show x.n-s.length=x.n-(s.length+1)+1 by omega,cube_succ]
    simp [List.map_append,List.map_map,Function.comp_def]

theorem outputs (x : Input) (i : Nat) :
    ((frontier x.n i).map (part x)).flatten = encode x.n x.solve := by
  rw [← List.flatMap_def]
  induction i with
  | zero => simp [frontier,part,encode,cube]
  | succ i ih =>
    rw [frontier,List.flatMap_assoc,← ih]
    rw [List.flatMap_def,List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun _ hs => pieces _ (live hs).1)

end MSSC.Chunks
