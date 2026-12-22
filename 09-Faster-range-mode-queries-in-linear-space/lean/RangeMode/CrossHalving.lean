module

public import RangeMode.CrossScan

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

/-- Bisection chooses a multiplier in a dyadic interval.
The cost of evaluating an interval sum uses the floor formula. -/
def window (f : Vec) (a r : Nat) := total (2^r) fun i => f (a+i)
def bisect (f : Vec) (a : Nat) : Nat → Nat
  | 0 => a
  | r+1 =>
    if window f a r ≤ window f (a+2^r) r then bisect f a r
    else bisect f (a+2^r) r

theorem window_add (f : Vec) (a r : Nat) :
    window f a (r+1) = window f a r+window f (a+2^r) r := by
  simp only [window,Nat.pow_succ,Nat.mul_two,Mix.total_plus,Nat.add_assoc]

theorem bisect_spec (f : Vec) (a r : Nat) :
    bisect f a r < a+2^r ∧ 2^r*f (bisect f a r) ≤ window f a r := by
  induction r generalizing a with
  | zero => simp [bisect,window,total]
  | succ r ih =>
    have hh := ih a
    have ht := ih (a+2^r)
    rw [bisect,window_add,Nat.pow_succ']
    split <;> rw [Nat.mul_assoc] <;> omega

theorem good_seed {N : Nat} (hn : N = 2^N.log2) (f : Vec) :
    bisect f 0 N.log2 < N ∧ N*f (bisect f 0 N.log2) ≤ total N f := by
  have hh := bisect_spec f 0 N.log2
  simpa only [window,← hn,Nat.zero_add] using hh

theorem arc_floor {C R d z : Nat} (hc : 0 < C) (hr : 8 ≤ R) (hd : 0 < d) :
    bit (arcEvent C R d z) + (z*d+3*C+(C*R-6*C))/(C*R) =
      (z*d+3*C)/(C*R)+1 := by
  have hn : 0 < C*R := Nat.mul_pos hc (by omega)
  have hv : 6*C < C*R := by rw [Nat.mul_comm C R]; exact Nat.mul_lt_mul_of_pos_right (by omega) hc
  have ht : C*R-6*C < C*R := by omega
  rw [Nat.add_div hn,Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht]
  unfold bit arcEvent
  simp only [decide_eq_true_eq,hd,true_and]
  split <;> split <;> omega

namespace Spec

abbrev Rows := Nat → Strip
abbrev Targets := Nat → Nat → Nat

def world (s : Spec) (q : Nat) (x : Rows) (t : Targets) (z : Nat) :=
  total q (fun i => total q (fun j => s.faults z (t i j) (x i) (x j)))

def selected (s : Spec) (q : Nat) (x : Rows) (t : Targets) :=
  bisect (s.world q x t) 0 s.N.log2

def bad (s : Spec) (z : Nat) (x : Rows) (t : Targets) (i j : Nat) :=
  decide (s.B < s.w*s.w*s.faults z (t i j) (x i) (x j))

def credit (s : Spec) := 28*(s.w*s.w)*(s.w*s.w)*(s.U+2)

structure Ready (s : Spec) (q : Nat) (x : Rows) (t : Targets) (Y : Nat) : Prop where
  pow : s.N = 2^s.N.log2
  size : q*s.credit ≤ s.B*Y*s.R
  fit : ∀ i < q, ∀ j < q, ∀ k < s.m,
    (x i k).id ≤ s.C ∧ (x i k).rank+t i j+s.U ≤ s.C

theorem world_rate {s : Spec} {q : Nat} {x : Rows} {t : Targets} {Y : Nat}
    (h : s.Ready q x t Y) :
    s.N*s.world q x t (s.selected q x t) ≤
      q*(q*(s.span*(s.w*(s.w*((s.U+2)*(14*s.C)))))) := by
  apply Nat.le_trans (good_seed h.pow _).2
  unfold world
  rw [total_flip]
  apply total_bound; intro i hi
  rw [total_flip]
  apply total_bound; intro j hj
  apply faults_rate (h.fit i hi j hj)
  intro k hk
  obtain ⟨ha,hb⟩ := h.fit j hj i hi k hk
  exact ⟨ha,by omega⟩

theorem world_bad {s : Spec} {q : Nat} {x : Rows} {t : Targets} {Y : Nat}
    (h : s.Ready q x t Y) :
    let z := s.selected q x t
    total q (fun i => total q (fun j => bit (s.bad z x t i j))) ≤ q*(s.B*Y) := by
  intro z
  let count := total q (fun i => total q (fun j => bit (s.bad z x t i j)))
  have he : s.B*count ≤ s.w*s.w*s.world q x t z := by
    unfold count world
    rw [← total_scale,← total_scale]
    apply total_le; intro i _
    rw [← total_scale,← total_scale]
    apply total_le; intro j _
    unfold bit bad
    simp only [decide_eq_true_eq]; split
    · rw [Nat.mul_one]; omega
    · rw [Nat.mul_zero]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ s.hb
  apply Nat.le_of_mul_le_mul_left _ s.np
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (world_rate h))
  calc
    _ = q*s.B*s.C*(q*s.credit) := by
      rw [span,← Nat.two_mul,credit,show (28:Nat) = 2*14 by decide]
      ac_rfl
    _ ≤ q*s.B*s.C*(s.B*Y*s.R) := Nat.mul_le_mul_left _ h.size
    _ = _ := by unfold N; ac_rfl

end Spec

end RangeMode.Cross
