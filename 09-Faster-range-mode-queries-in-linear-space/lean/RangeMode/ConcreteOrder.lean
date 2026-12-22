module

public import RangeMode.ConcreteImage

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def low (x d : Nat) := decide (x/2^d%2 ≤ 0)

def zeroBit (A : List Nat) (d i : Nat) := low (Positions.key A i) d

def part (A : List Nat) (d : Nat) (lo : Bool) (i : Nat) :=
  if lo then zeroBit A d i else !(zeroBit A d i)

def distribute (A : List Nat) (d : Nat) (xs : List Nat) :=
  xs.filter (part A d true) ++ xs.filter (part A d false)

theorem low_split (x d : Nat) :
    x % 2^(d+1) = x % 2^d + if low x d then 0 else 2^d := by
  have he := Nat.mod_add_div (x % (2^d*2)) (2^d)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at he
  have hl := Nat.mod_lt (x / 2^d) (by decide : 0 < 2)
  rw [Nat.pow_succ,← he,low]
  split
  · rename_i h
    have hh := of_decide_eq_true h
    rw [show x/2^d%2 = 0 by omega,Nat.mul_zero]
  · rename_i h
    have hh : ¬ x/2^d%2 ≤ 0 := fun h' => h (decide_eq_true h')
    rw [show x/2^d%2 = 1 by omega,Nat.mul_one]

def Before (f : Nat → Nat) (i j : Nat) := f i < f j ∨ (f i = f j ∧ i < j)

def bitsKey (A : List Nat) (d i : Nat) := Positions.key A i % 2^d

structure Order (A : List Nat) (d : Nat) (xs : List Nat) : Prop where
  perm : xs.Perm (List.range A.length)
  lt : xs.Pairwise (Before (bitsKey A d))

theorem Order.len {A d xs} (h : Order A d xs) : xs.length = A.length :=
  h.perm.length_eq.trans List.length_range

theorem Order.bound {A d xs} (h : Order A d xs) {i} (hi : i ∈ xs) : i < A.length :=
  List.mem_range.mp (h.perm.mem_iff.mp hi)

theorem initial_order (A : List Nat) : Order A 0 (List.range A.length) :=
  ⟨List.Perm.refl _,List.pairwise_lt_range.imp (by intro i j h; simp [Before,bitsKey,h,Nat.mod_one])⟩

theorem Order.same {A d xs} (h : Order A d xs) (p : Bool) :
    (xs.filter (part A d p)).Pairwise (Before (bitsKey A (d+1))) := by
  apply (h.lt.filter (part A d p)).imp_of_mem
  intro i j hi hj hij
  have ei := (List.mem_filter.mp hi).2
  have ej := (List.mem_filter.mp hj).2
  have eg : low (Positions.key A i) d = low (Positions.key A j) d := by
    cases p <;> simp [part,zeroBit] at ei ej <;> rw [ei,ej]
  unfold Before bitsKey at hij ⊢
  rw [low_split,low_split,eg]
  omega

theorem Order.next {A d xs} (h : Order A d xs) : Order A (d+1) (distribute A d xs) := by
  refine ⟨(List.filter_append_perm (zeroBit A d) xs).trans h.perm,
    List.pairwise_append.mpr ⟨h.same true,h.same false,?_⟩⟩
  intro i hi j hj
  have ei := (List.mem_filter.mp hi).2
  have ej := (List.mem_filter.mp hj).2
  simp [part,zeroBit] at ei ej
  left
  unfold bitsKey
  rw [low_split,low_split,ei,ej]
  have ht := Nat.mod_lt (Positions.key A i) (Nat.pow_pos (by decide : 0 < 2) (n := d))
  simp only [Bool.false_eq_true,ite_false,ite_true]
  omega

theorem Order.full {A d xs} (h : Order A d xs) (keys : ∀ x ∈ A, x < 2^d) :
    xs.Pairwise (Before (Positions.key A)) := by
  have he : ∀ i ∈ xs, bitsKey A d i = Positions.key A i := by
    intro i hi
    apply Nat.mod_eq_of_lt
    rw [Positions.key_eq (h.bound hi)]
    exact keys _ (List.getElem_mem _)
  apply h.lt.imp_of_mem
  intro i j hi hj hij
  unfold Before at hij
  rw [he i hi,he j hj] at hij
  exact hij

end RangeMode.Concrete
