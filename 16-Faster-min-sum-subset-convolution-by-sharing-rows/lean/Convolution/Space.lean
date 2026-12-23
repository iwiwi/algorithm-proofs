module

public import Convolution.TrieSpace
public import Convolution.Determinacy

@[expose] public section
set_option autoImplicit false

/-! Cumulative storage for all outputs and all intermediate stored data.
The constants assume immutable references and a fixed program. -/

namespace MSSC

theorem Arithmetic.lower (a : Arithmetic) (x y : Nat) :
    bits x + bits y ≤ a.cost (bits x) (bits y) := by
  have h : bits x + bits y ≤ bits x * bits y := by
    unfold bits; rw [Nat.add_mul,Nat.mul_add]; omega
  cases a <;> first | exact h | exact Nat.le_refl _

theorem arithmetic_bound (a : Arithmetic) (x y : Int) :
    bits (a.apply x y).natAbs ≤ bits x.natAbs + bits y.natAbs + 3 := by
  let n := bits x.natAbs + bits y.natAbs
  have hx : x.natAbs ≤ 2^n := Nat.le_trans (bits_pow_bound _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hy : y.natAbs ≤ 2^n := Nat.le_trans (bits_pow_bound _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  have he : (a.apply x y).natAbs ≤ 2^(n+1) := by
    rw [Nat.pow_succ]
    cases a <;> simp only [Arithmetic.apply]
    · have := Int.natAbs_add_le x y; omega
    · have := Int.natAbs_sub_le x y; omega
    · apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by decide))
      unfold n; rw [Nat.pow_add,Int.natAbs_mul]
      exact Nat.mul_le_mul (bits_pow_bound _) (bits_pow_bound _)
    · have := Int.natAbs_ediv_le_natAbs x y; omega
    · by_cases h : y=0
      · rw [h,Int.emod_zero]; omega
      · have := Int.emod_lt x h
        have := Int.emod_nonneg x h
        omega
    · split <;> omega
    · rw [Int.min_def]; split <;> omega
    · rw [Int.max_def]; split <;> omega
  exact Nat.le_trans (bits_mono he) (by rw [bits,Nat.log2_two_pow]; exact Nat.le_refl _)

theorem allocation_bound (i : Instruction) (x : Datum) :
    (∃ v, i = .lit v) ∨ Allocate x (i.act x) (8*i.charge x + 8) := by
  have hx : Reach x x := .self
  cases i with
  | lit v => exact .inl ⟨v,rfl⟩
  | copy => exact .inr (.pad (.reuse hx) (Nat.zero_le _))
  | fst => exact .inr (.pad (.reuse hx.fst) (Nat.zero_le _))
  | snd => exact .inr (.pad (.reuse hx.snd) (Nat.zero_le _))
  | bitSize =>
    right
    apply (Allocate.num _).pad
    have := Nat.log2_le_self (bits x.natural)
    change (bits x.natural).log2 + 2 + 1 ≤ 8*bits x.natural+8
    omega
  | cast =>
    right
    apply (Allocate.signed _).pad
    simp only [Int.natAbs_natCast,Instruction.charge]
    omega
  | toNat =>
    right
    apply (Allocate.num _).pad
    have := bits_mono (show x.integer.toNat ≤ x.integer.natAbs by omega)
    rw [Instruction.charge]; omega
  | compute a =>
    right
    apply (Allocate.signed _).pad
    have := arithmetic_bound a x.fst.integer x.snd.integer
    have h := Arithmetic.lower a x.fst.integer.natAbs x.snd.integer.natAbs
    rw [Instruction.charge]; omega
  | move up =>
    right
    apply (Allocate.signed _).pad
    have he : bits ((2:Int)^x.snd.natural).natAbs = x.snd.natural+2 := by
      simp [bits,Int.natAbs_pow]
    have ha := arithmetic_bound (if up then .mul else .div) x.fst.integer
      ((2:Int)^x.snd.natural)
    rw [he] at ha
    cases up <;> simp only [Instruction.charge,dyadic,Bool.false_eq_true,↓reduceIte,
      Arithmetic.apply] at * <;> omega
  | eq => exact .inr (.pad (.flag _) (by omega))
  | nil => exact .inr (.pad (.reuse .nil) (Nat.zero_le _))
  | cons => exact .inr (.pad (.cons (.reuse hx.fst) (.reuse hx.snd)) (by omega))
  | empty => exact .inr (.pad (.flag _) (by omega))
  | tail => exact .inr (.pad (.reuse hx.tail) (Nat.zero_le _))
  | head => exact .inr (.pad (.reuse (hx.fst.head hx.snd)) (Nat.zero_le _))
  | length =>
    right
    apply (Allocate.num _).pad
    have := Nat.log2_le_self x.items.length
    simp only [Instruction.charge,bits]; omega
  | range =>
    right
    apply (Allocate.range (a := x.natural) (List.range x.natural)
      (fun _ h => Nat.le_of_lt (List.mem_range.mp h))).pad
    rw [List.length_range,Instruction.charge]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) (show bits x.natural+2 ≤ 2*bits x.natural by
      unfold bits; omega))
    rw [Nat.mul_left_comm,Nat.succ_eq_add_one]
    omega
  | zip => exact .inr (.pad (Allocate.zip hx.fst hx.snd) (by rw [Instruction.charge]; omega))
  | flatten => exact .inr (.pad (Allocate.flatten x) (by rw [Instruction.charge]; omega))
  | get => exact .inr (.pad (.reuse (hx.fst.snd.find hx.fst.fst _)) (Nat.zero_le _))
  | group =>
    right
    apply (Datum.build_space false x).pad
    exact Nat.add_le_add_left (by decide : 1 ≤ 8) _
  | scatter =>
    right
    apply (Datum.build_space true x).pad
    exact Nat.add_le_add_left (by decide : 1 ≤ 8) _

theorem Run.space {p : Program} {x y : Datum} {t : Nat} (h : Time p x y t) :
    Space p x y (32*t) := by
  induction h with
  | @atom x t i e =>
    change i.charge x + 1 ≤ t at e
    apply Run.atom
    refine ⟨by omega,?_⟩
    rcases allocation_bound i x with g|g
    · exact .inl g
    · exact .inr (g.pad (by omega))
  | pair _ _ _ h g => exact .pair h g (by simp only [Meter.link] at *; omega)
  | seq _ _ _ h g => exact .seq h g (by simp only [Meter.link] at *; omega)
  | yes _ _ h => exact .yes h (by simp only [Meter.link] at *; omega)
  | no _ _ h => exact .no h (by simp only [Meter.link] at *; omega)
  | empty _ => exact .empty (by simp only [Meter.link] at *; omega)
  | each _ _ _ h g => exact .each h g (by simp only [Meter.link] at *; omega)
  | zero _ => exact .zero (by simp only [Meter.link] at *; omega)
  | loop _ _ _ h g => exact .loop h g (by simp only [Meter.counter] at *; omega)
  | tree _ _ _ _ h g k => exact .tree h g k (by simp only [Meter.link] at *; omega)
  | nil _ => exact .nil (by simp only [Meter.link] at *; omega)
  | forest _ _ _ h g => exact .forest h g (by simp only [Meter.link] at *; omega)

end MSSC
