module
public import Reach.Gadget

@[expose] public section

/-! Canonical segment tree nodes for half-open integer intervals, including
the number of inspections made by the recursion. Children have height one
less than the parent. A node (b,h) represents [b,b+2^h). -/
namespace Reach.Dyadic

abbrev Cell := Nat × Nat

def member (i : Nat) (c : Cell) := c.1 ≤ i ∧ i < c.1 + 2^c.2

inductive Step : Rel Cell where
  | left (b k : Nat) : Step (b,k+1) (b,k)
  | right (b k : Nat) : Step (b,k+1) (b+2^k,k)

theorem member_step {a c : Cell} {i : Nat} (s : Step a c) (h : member i c) :
    member i a := by
  cases s <;> simp only [member,Nat.pow_succ] at * <;> omega

theorem subset {a c : Cell} {i : Nat} (s : Path Step a c) (h : member i c) :
    member i a := by
  induction s with
  | nil => exact h
  | step _ e ih => exact ih (member_step e h)

theorem leaf (b h i : Nat) : Path Step (b,h) (i,0) ↔ member i (b,h) := by
  constructor
  · exact fun r => subset r (by simp [member])
  · induction h generalizing b with
    | zero =>
      intro h
      have e : i = b := by simp only [member,Nat.pow_zero] at h; omega
      subst i
      exact .nil
    | succ k ih =>
      simp only [member,Nat.pow_succ]
      intro h
      by_cases e : i < b+2^k
      · exact (Path.edge (Step.left _ _)).trans (ih b ⟨h.1,e⟩)
      · exact (Path.edge (Step.right _ _)).trans (ih (b+2^k) ⟨by simp; omega,by simp; omega⟩)

def all : Nat → Nat → List Cell
  | 0, b => [(b,0)]
  | k+1,b => (b,k+1) :: (all k b ++ all k (b+2^k))

theorem all_size (h b : Nat) : (all h b).length + 1 = 2 * 2^h := by
  induction h generalizing b with
  | zero => rfl
  | succ k ih =>
    have p := ih b
    have q := ih (b+2^k)
    simp only [all,List.length_cons,List.length_append,Nat.pow_succ]
    omega

theorem root_mem (h b : Nat) : (b,h) ∈ all h b := by
  cases h <;> simp [all]

theorem closed {x y : Cell} (h b : Nat) (m : x ∈ all h b) (e : Step x y) :
    y ∈ all h b := by
  induction h generalizing b with
  | zero =>
    simp only [all,List.mem_singleton] at m
    subst x
    cases e
  | succ k ih =>
    simp only [all,List.mem_cons,List.mem_append] at *
    rcases m with rfl|l|r
    · cases e with
      | left => exact .inr (.inl (root_mem _ _))
      | right => exact .inr (.inr (root_mem _ _))
    · exact .inr (.inl (ih _ l))
    · exact .inr (.inr (ih _ r))

def contains (l r b h : Nat) : Bool := decide (l ≤ b ∧ b+2^h ≤ r)
def apart (l r b h : Nat) : Bool := decide (r ≤ l ∨ r ≤ b ∨ b+2^h ≤ l)

def select (l r : Nat) : Nat → Nat → List Cell
  | 0,b => if contains l r b 0 then [(b,0)] else []
  | k+1,b =>
    if contains l r b (k+1) then [(b,k+1)]
    else if apart l r b (k+1) then []
    else select l r k b ++ select l r k (b+2^k)

def visits (l r : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,b =>
    if contains l r b (k+1) then 1
    else if apart l r b (k+1) then 1
    else 1 + visits l r k b + visits l r k (b+2^k)

theorem in_tree {q : Cell} {l r h b : Nat} (m : q ∈ select l r h b) :
    q ∈ all h b := by
  induction h generalizing b with
  | zero => unfold select at m; split at m <;> simp_all [all]
  | succ k ih =>
    rw [select] at m
    split at m
    · simp only [List.mem_singleton] at m
      subst q
      exact root_mem _ _
    · split at m
      · contradiction
      · rw [List.mem_append] at m
        simp only [all,List.mem_cons,List.mem_append]
        exact .inr (m.imp ih ih)

theorem selected (l r h b i : Nat) :
    (∃ c, c ∈ select l r h b ∧ member i c) ↔ member i (b,h) ∧ l ≤ i ∧ i < r := by
  induction h generalizing b with
  | zero =>
    rw [select]
    split <;> simp [contains,member] at * <;> omega
  | succ k ih =>
    rw [select]
    split
    · simp only [contains,decide_eq_true_eq,member,List.mem_singleton,exists_eq_left] at *
      omega
    · split
      · simp [apart,member] at *
        omega
      · simp only [List.mem_append,or_and_right,exists_or]
        rw [ih,ih]
        simp only [member,Nat.pow_succ]
        omega

theorem output_le (l r h b : Nat) : (select l r h b).length ≤ visits l r h b := by
  induction h generalizing b with
  | zero => simp only [select,visits]; split <;> simp
  | succ k ih =>
    have left := ih b
    have right := ih (b+2^k)
    simp only [select,visits]
    split
    · simp
    · split
      · simp
      · rw [List.length_append]; omega

def inside (b w i : Nat) : Nat := if b < i ∧ i < b+w then 1 else 0
def cuts (l r b h : Nat) := inside b (2^h) l + inside b (2^h) r

theorem children (l r b k : Nat) :
    cuts l r b k + cuts l r (b+2^k) k ≤ cuts l r b (k+1) := by
  have bound (i : Nat) :
      inside b (2^k) i + inside (b+2^k) (2^k) i ≤ inside b (2^(k+1)) i := by
    unfold inside
    rw [Nat.pow_succ]
    split <;> split <;> split <;> omega
  have u := bound l
  have v := bound r
  unfold cuts
  omega

theorem nontrivial {l r b k : Nat} (a : ¬contains l r b k = true)
    (e : ¬apart l r b k = true) : 1 ≤ cuts l r b k := by
  simp only [contains,apart,decide_eq_true_eq] at a e
  unfold cuts inside
  split <;> split <;> omega

theorem charge (l r h b : Nat) :
    visits l r h b ≤ 1 + 2*h*cuts l r b h := by
  induction h generalizing b with
  | zero => simp [visits]
  | succ k ih =>
    rw [visits]
    split
    · omega
    · split
      · omega
      · rename_i u v
        have cut := nontrivial u v
        have x := ih b
        have y := ih (b+2^k)
        have a := Nat.mul_le_mul_left (2*k) (children l r b k)
        rw [Nat.mul_add] at a
        rw [Nat.mul_succ,Nat.add_mul]
        omega

theorem logarithmic (l r h b : Nat) : visits l r h b ≤ 1+4*h := by
  have two : cuts l r b h ≤ 2 := by unfold cuts inside; split <;> split <;> omega
  have cost := charge l r h b
  have le := Nat.mul_le_mul_left (2*h) two
  omega

end Reach.Dyadic
