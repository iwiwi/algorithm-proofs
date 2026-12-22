module

public import RangeMode.Slow

@[expose] public section

namespace RangeMode.Patch

def From (a : Nat) : List Nat → Prop
  | [] => True
  | e::E => 2*e ≤ a+2 ∧ From (a+e) E

theorem width_append (E F : List Nat) : width (E++F) = width E + width F := by
  induction E with
  | nil => simp [width]
  | cons e E ih =>
    unfold width at *
    rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

theorem width_reverse (E : List Nat) : width E.reverse = width E := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.reverse_cons,width_append,ih,Nat.add_comm]
    simp [width]

theorem from_append (a : Nat) (E F : List Nat) :
    From a (E++F) ↔ From a E ∧ From (a+width E) F := by
  induction E generalizing a with
  | nil => simp [From,width]
  | cons e E ih =>
    rw [List.cons_append,From,From,ih]
    simp only [width,List.sum_cons,Nat.add_assoc,and_assoc]

theorem slow_of {a : Nat} {E : List Nat} (hl : From a E)
    (hr : From 0 E.reverse) : Slow a E := by
  induction E generalizing a with
  | nil => exact True.intro
  | cons e E ih =>
    rw [List.reverse_cons,from_append,width_reverse,Nat.zero_add] at hr
    rw [From] at hl
    rw [Slow]
    exact ⟨hl.1,hr.2.1,ih hl.2 hr.1⟩

theorem from_bounded {a b : Nat} {E : List Nat} (ha : 2*b ≤ a+2)
    (hb : ∀ x ∈ E, x ≤ b) : From a E := by
  induction E generalizing a with
  | nil => exact True.intro
  | cons e E ih =>
    have he := hb e List.mem_cons_self
    rw [From]
    exact ⟨by omega,ih (by omega) (fun x hx => hb x (List.mem_cons_of_mem _ hx))⟩

def arm : Nat → List Nat
  | 0 => []
  | r+1 => arm r ++ [2^r,2^r]

theorem arm_length (r : Nat) : (arm r).length = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [arm,ih,Nat.mul_succ]

theorem arm_width (r : Nat) : width (arm r) + 2 = 2*2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [arm,width_append,Nat.pow_succ]
    simp only [width,List.sum_cons,List.sum_nil] at *
    omega

theorem arm_from (r : Nat) : From 0 (arm r) := by
  induction r with
  | zero => exact True.intro
  | succ r ih =>
    rw [arm,from_append,Nat.zero_add]
    have hw := arm_width r
    exact ⟨ih,from_bounded (b := 2^r) (by omega) (by simp)⟩

theorem arm_small (r : Nat) : ∀ e ∈ arm r, e ≤ 2^r := by
  induction r with
  | zero => simp [arm]
  | succ r ih =>
    intro e he
    simp [arm] at he
    rw [Nat.pow_succ]
    rcases he with h|h
    · have := ih e h; omega
    · omega

def center (b c : Nat) := [min b c,min b (c-b),min b (c-2*b),min b (c-3*b)]

theorem center_small (b c : Nat) : ∀ x ∈ center b c, x ≤ b := by
  intro x h
  simp only [center,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem center_width {b c : Nat} (h : c ≤ 4*b) : width (center b c) = c := by
  simp only [width,center,List.sum_cons,List.sum_nil]; omega

def chain (r : Nat) (C : List Nat) := arm r ++ (C ++ (arm r).reverse)

theorem chain_from {r : Nat} {C : List Nat} (hc : ∀ e ∈ C, e ≤ 2^r) :
    From 0 (chain r C) := by
  rw [chain,from_append,Nat.zero_add]
  refine ⟨arm_from _,from_bounded (b := 2^r) (Nat.le_of_eq (arm_width _).symm) ?_⟩
  intro e he
  simp only [List.mem_append,List.mem_reverse] at he
  exact he.elim (hc e) (arm_small r e)

theorem chain_slow {r : Nat} {C : List Nat} (hc : ∀ e ∈ C, e ≤ 2^r) :
    Slow 0 (chain r C) := by
  apply slow_of (chain_from hc)
  have he : (chain r C).reverse = chain r C.reverse := by simp [chain,List.append_assoc]
  rw [he]
  exact chain_from (fun e h => hc e (List.mem_reverse.mp h))

def levels (p : Nat) := (p/4+1).log2
def layout (p : Nat) :=
  let r := levels p
  chain r (center (2^r) (p - 2*width (arm r)))

theorem bounds_levels (p : Nat) :
    4*2^levels p ≤ p+4 ∧ p+4 < 8*2^levels p := by
  have hp : p/4+1 ≠ 0 := by omega
  have hl := Nat.log2_self_le hp
  have hu := (Nat.log2_lt hp).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at hu
  unfold levels; omega

theorem slow_layout (p : Nat) : Slow 0 (layout p) :=
  chain_slow (center_small _ _)

theorem width_layout (p : Nat) : width (layout p) = p := by
  have h := bounds_levels p
  have hw := arm_width (levels p)
  have hh : p - 2*width (arm (levels p)) ≤ 4*2^levels p := by omega
  simp only [layout,chain,width_append,center_width hh,width_reverse]
  omega

theorem length_layout (p : Nat) : (layout p).length = 4*(levels p+1) := by
  simp only [layout,chain,List.length_append,arm_length,List.length_reverse,center,
    List.length_cons,List.length_nil]
  omega

theorem short_layout (p : Nat) : (layout p).length ≤ p+4 := by
  have hl : levels p < 2^levels p := Nat.lt_two_pow_self
  have hh := bounds_levels p
  rw [length_layout]; omega

theorem keys_layout (p : Nat) : keys (layout p) ≤ (p+4)^4 * 2^p := by
  have hh := bounds_levels p
  rw [keys,length_layout,period,width_layout,Nat.mul_comm 4, Nat.pow_mul]
  apply Nat.mul_le_mul_right
  refine Nat.pow_le_pow_left ?_ _
  rw [Nat.pow_succ]; omega

end RangeMode.Patch
