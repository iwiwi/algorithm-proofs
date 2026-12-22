module

public import RangeMode.ConcreteResult

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

/-- Slot f holds the zero-based position of the first increase from f
to f+1. Slots that have not been attained carry no invariant. -/
structure Rise (A : List Nat) (s f t : Nat) : Prop where
  before : peak A s t=f
  after : peak A s (t+1)=f+1
  fits : f+1 ≤ freq A s (t+1) (Positions.key A t)
  start : s≤t

def Filled (A : List Nat) (s p B j : Nat) (m : Tape) :=
  ∀ f, f<2*B → f<peak A s j → Rise A s f (m (p+f))

variable {A : List Nat} {s p B j f t n : Nat} {m v : Tape}

theorem Rise.test (h : Rise A s f t) : t<j ↔ f<peak A s j := by
  constructor
  · intro hj; exact Nat.le_trans (Nat.le_of_eq h.after.symm) (peak_mono A s hj)
  intro hx
  exact Nat.lt_of_not_ge fun hj =>
    Nat.not_le.mpr hx (Nat.le_trans (peak_mono A s hj) (Nat.le_of_eq h.before))

theorem Rise.works (h : Rise A s f t) (ht : t<j) :
    f+1 ≤ freq A s j (Positions.key A t) := by
  rw [freq_add A _ (Nat.le_succ_of_le h.start) ht]
  exact Nat.le_trans h.fits (Nat.le_add_right _ _)

theorem advance (h : Filled A s p B j m) (hj : j<A.length)
    (h₁ : ∀ f, f<peak A s j → v (p+f)=m (p+f))
    (h₂ : peak A s j<2*B → v (p+peak A s j)=j) :
    Filled A s p B (j+1) v := by
  intro f hf hx
  by_cases he : f<peak A s j
  · rw [h₁ f he]; exact h f hf he
  have hs : s≤j := by
    apply Classical.byContradiction; intro h'
    rw [empty_peak A (by omega)] at hx; omega
  have ht := peak_step hs hj
  have := upper A s j (Positions.key A j)
  have h' : f=peak A s j := by omega
  subst f
  rw [h₂ hf]
  refine ⟨rfl,by omega,?_,hs⟩
  rw [freq_step hs hj,ite_eq_left rfl]; omega

def addr (n B i : Nat) := 6*n+i*B*3

structure Shape (n B Q : Nat) : Prop where
  pos : 0<n
  bp : 0<B
  low : n<Q*B
  high : Q*B≤2*n

structure Ready (A : List Nat) (s p B : Nat) (m : Tape) : Prop where
  filled : Filled A s p B A.length m
  last : m (p+2*B)=peak A s A.length

structure Book (A : List Nat) (B Q : Nat) (m : Tape) : Prop where
  pos : Positions.Correct A (occ A.length m)
  header : m (5*A.length)=B
  rows : ∀ i<Q, Ready A (i*B) (addr A.length B i) B m

theorem Ready.keep (h : Ready A s p B m) (hk : Keep n m v) (hs : p+2*B<n) :
    Ready A s p B v := by
  constructor
  · intro f hf h'; rw [hk _ (by omega)]; exact h.filled _ hf h'
  exact (hk _ hs).trans h.last

theorem addr_step (n B i : Nat) : addr n B (i+1) = addr n B i+3*B := by
  rw [addr,addr,Nat.succ_mul,Nat.add_mul]; omega

theorem shape_bound {Q : Nat} (h : Shape n B Q) {i} (hi : i<Q) :
    6*n≤addr n B i ∧ addr n B (i+1)≤12*n ∧ i*B≤2*n ∧ B≤2*n ∧ Q≤2*n := by
  have := Nat.le_trans (Nat.mul_le_mul_right B hi) h.high
  rw [Nat.succ_mul] at this
  have := Nat.le_trans (Nat.le_mul_of_pos_right Q h.bp) h.high
  rw [addr_step,addr]; omega

end RangeMode.Fine
