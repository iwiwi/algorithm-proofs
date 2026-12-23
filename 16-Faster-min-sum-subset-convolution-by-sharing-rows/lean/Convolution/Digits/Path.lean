module

public import Convolution.Digits.Split

@[expose] public section
set_option autoImplicit false

/-! The state for a node is the state after all preceding nodes at
that depth. The executable schedule needs only the leaf states.
Higher minima can be reconstructed without higher active lists. -/

namespace MSSC.Heavy.Digit

def before (q : Digit) (r : Rows) (j : Nat) : Nat → Rows
  | 0 => r
  | i+1 => (q.node j i).next (q.before r j i)

def answer (q : Digit) (r : Rows) (j i : Nat) :=
  (q.node j i).best (q.before r j i)

def lost (q : Digit) (r : Rows) (j i : Nat) :=
  (q.node j i).discard (q.before r j i)

variable {q : Digit} {r : Rows} {s : Mask}

theorem live (h : Full q.n r) (j i : Nat) : Full q.n (q.before r j i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [before]
    have he := node_dim q j i
    exact he ▸ next_full (he.symm ▸ ih : Full (q.node j i).n (q.before r j i))

theorem current (h : Full q.n r) (j i : Nat) :
    Full (q.node j i).n (q.before r j i) := by
  rw [node_dim]; exact live h j i

theorem answer_bound (h : Full q.n r) (j i : Nat) (s : Mask) :
    (q.answer r j i s).natAbs ≤ 2^((q.node j i).w+2) := best_bound (current h j i) s

theorem answer_off (h : s ∉ cube q.n) (r : Rows) (j i : Nat) : q.answer r j i s = 0 := by
  simp [answer,best,support,node_dim,h]

theorem spent (q : Digit) (r : Rows) (j i : Nat) :
    mass (List.range i) (q.lost r j) + volume q.n (q.before r j i) = volume q.n r := by
  induction i with
  | zero => simp [before]
  | succ i ih =>
    have a := next_volume (q.node j i) (q.before r j i)
    rw [node_dim] at a
    rw [List.range_succ,mass_append,mass_cons,mass_nil,Nat.add_zero,before]
    unfold lost at *
    omega

theorem balance (q : Digit) (r : Rows) (j i : Nat) :
    volume q.n (q.before r j i) ≤ volume q.n r :=
  Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq (spent q r j i))

theorem aligned (h : Full q.n r) (j i : Nat) :
    q.before r (j+1) (2*i) = q.before r j i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,before,before,before,ih]
    exact ((q.children j i).rows (current h j i)).symm

def fuse (n w : Nat) (f g : Table) :=
  support (cube n) (fun s => f s*(2:Int)^w + g s)

theorem combine (h : Full q.n r) (j i : Nat) :
    fuse q.n (q.node (j+1) (2*i+1)).w
      (q.answer r (j+1) (2*i)) (q.answer r (j+1) (2*i+1)) = q.answer r j i := by
  funext s
  by_cases hs : s ∈ cube q.n
  · rw [fuse,support_on _ hs]
    unfold answer
    rw [before,aligned h]
    exact ((q.children j i).exact (current h j i) s).symm
  · rw [fuse,support_off _ hs,answer_off hs]

end MSSC.Heavy.Digit
