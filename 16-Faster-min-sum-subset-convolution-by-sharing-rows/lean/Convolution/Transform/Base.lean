module

public import Convolution.Extras
public import Convolution.Transform.Opposite

@[expose] public section
set_option autoImplicit false

/-! Basic integer convolution and array identities. -/

namespace MSSC
variable {A B C : Type}

theorem total_gate (xs : List A) (p : Prop) [Decidable p] (f : A → Int) :
    (if p then total xs f else 0) = total xs (fun x => if p then f x else 0) := by
  split <;> simp [*]

theorem total_rectangle (l : List A) (r : List B) (s : List C)
    (f : A → B → C → Int) :
    total l (fun i => total r fun j => total s (f i j)) =
    total r (fun j => total s (fun k => total l (fun i => f i j k))) := by
  rw [total_swap l r]
  exact total_congr (fun _ _ => total_swap l s _)

/-- Decompose an index into a high part and a digit. -/
theorem chunks (n b : Nat) (f : Nat → Int) :
    total (List.range (n*b)) f =
      total (List.range n) (fun u => total (List.range b) fun i => f (u*b+i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add, total_append, ih, List.range_succ, total_append]
    simp

def cyclic (m : Nat) (f g : Nat → Int) (z : Nat) :=
  total (List.range m) fun i => total (List.range m) fun j =>
    if (i+j)%m=z then f i*g j else 0

theorem cyclic_off {m z : Nat} (pos : 0 < m) (h : m ≤ z) (f g : Nat → Int) :
    cyclic m f g z = 0 := by
  apply total_vanish
  intro i _
  apply total_vanish
  intro j _
  rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) h))]

theorem total_cut {m n : Nat} (h : m ≤ n) {f g : Nat → Int}
    (small : ∀ i, i < m → f i = g i) (large : ∀ i, m ≤ i → f i = 0) :
    total (List.range n) f = total (List.range m) g := by
  rw [show n = m + (n-m) by omega,List.range_add,total_append,total_map]
  rw [total_congr (xs := List.range m) (f := f) (g := g)
    (fun i hi => small i (List.mem_range.mp hi))]
  rw [total_vanish (xs := List.range (n-m)) (f := fun z => f (m+z))
    (fun i _ => large _ (Nat.le_add_right _ _)),Int.add_zero]

theorem cyclic_bound {m s : Nat} {f g : Nat → Int}
    (hf : ∀ z, (f z).natAbs ≤ s) (hg : ∀ z, (g z).natAbs ≤ s) (z : Nat) :
    (cyclic m f g z).natAbs ≤ m*(m*(s*s)) := by
  apply Nat.le_trans (abs_sum (b := m*(s*s)) ?_) (by simp)
  intro i _
  apply Nat.le_trans (abs_sum (b := s*s) ?_) (by simp)
  intro j _
  split
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hf _) (hg _)
  · exact Nat.zero_le _

end MSSC
