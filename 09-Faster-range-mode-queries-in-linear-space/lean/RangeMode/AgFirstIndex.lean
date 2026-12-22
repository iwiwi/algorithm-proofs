module

public import RangeMode.AgEmbed
public import RangeMode.AgSlide

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor

open Cross.Wide (factorW)

/-- The search loops over all h-word strings in radix 2^w. No such
radix or string is put into a single RAM word. -/
def limit (n : Nat) := (2^words 20 n)^kept n

def trialImage (n j : Nat) := candidate (words 20 n) (kept n) j

def factor (q : Program) (c : Nat) :=
  100000+5*extent q+10*c+factorW Bulk.standard 1

structure Task (q : Program) (c : Nat) where
  A : List Nat
  legal : Admissible A
  big : factor q c≤A.length
  first : Nat
  bound : first<limit A.length
  valid : ReadyIndex q A (kept A.length) (trialImage A.length first) (c*parameter A.length)
  none : ∀ j<first,
    ¬ ReadyIndex q A (kept A.length) (trialImage A.length j) (c*parameter A.length)

variable {q : Program} {c : Nat}

namespace Task

def n (i : Task q c) := i.A.length
def t (i : Task q c) := c*parameter i.n
def u (i : Task q c) := kept i.n+i.t
def fence (i : Task q c) := i.n+kept i.n
def capacity (i : Task q c) := factor q c*i.n

theorem exists_input {A : List Nat} (ha : Admissible A) (hb : factor q c≤A.length)
    (witness : ∃ m, ReadyIndex q A (kept A.length) m (c*parameter A.length)) :
    ∃ i : Task q c, i.A=A := by
  let ok j := ReadyIndex q A (kept A.length) (trialImage A.length j) (c*parameter A.length)
  obtain ⟨m,hm⟩ := witness
  obtain ⟨j,hj,he⟩ := represents hm.1.data hm.1.pad
  have ht : trialImage A.length j=m := he
  obtain ⟨k,hk,hv,he⟩ := least (b:=limit A.length) ok ⟨j,hj,by unfold ok; rw [ht]; exact hm⟩
  exact ⟨⟨A,ha,hb,k,hk,hv,he⟩,rfl⟩

theorem pos (i : Task q c) : 0<i.n := i.legal.1

theorem top (i : Task q c) : i.t≤2*c*i.n := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (param_le i.pos))
  exact Nat.le_of_eq (by ac_rfl)

theorem room_for (i : Task q c) :
    i.fence+1+simSpace q i.u<i.capacity := by
  have hx : extent q≤extent q*i.n := Nat.le_mul_of_pos_right _ i.pos
  have ht := i.top
  have hp := i.pos
  unfold capacity factor
  simp only [Nat.add_mul,Nat.mul_assoc] at ht ⊢
  simp only [fence,simSpace,stateSize,u,kept]
  omega

theorem fits (i : Task q c) : i.capacity<2^words 20 i.n := by
  have he : factor q c≤i.n := i.big
  have hn := Nat.lt_log2_self (n:=i.n)
  apply Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_of_le_of_lt he hn) (Nat.le_of_lt hn) (Nat.pow_pos (by decide)))
  rw [←Nat.pow_add,words]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem order (i : Task q c) : 2+2*i.n+kept i.n+c+factorW Bulk.standard 1<i.capacity := by
  have hh := Nat.le_mul_of_pos_right c i.pos
  have := Nat.le_mul_of_pos_right (factorW Bulk.standard 1) i.pos
  have := i.pos
  unfold capacity factor kept
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem frozen (i : Task q c) (j : Nat) :
    Frozen i.A (kept i.n) (trialImage i.n j) :=
  ⟨i.valid.1.limit,i.valid.1.header,candidate_small _ _ _,candidate_pad _ _ _⟩

theorem stop (i : Task q c) (hc : 0<c) (j : Nat) (hj : j≤i.first) :
    approves q i.A (trialImage i.n j) (kept i.n) i.t = decide (j=i.first) := by
  apply Bool.eq_iff_iff.mpr
  rw [t,approves_iff (i.frozen j) (Nat.mul_pos hc (parameter_pos _)),decide_eq_true_eq]
  rcases Nat.lt_or_eq_of_le hj with h|h
  · exact iff_of_false (i.none j h) (Nat.ne_of_lt h)
  subst j; exact iff_of_true i.valid rfl

end Task
end Monitor

end RangeMode.AG
