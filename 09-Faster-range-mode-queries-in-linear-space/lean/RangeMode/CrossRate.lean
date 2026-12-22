module

public import RangeMode.CrossArc

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

theorem arc_rate {C R d : Nat} (hr : 8 ≤ R) (hc : 0 < C) (hd : d ≤ C) :
    total (C*R) (fun z => bit (arcEvent C R d z)) ≤ 14*C := by
  by_cases h0 : d = 0
  · simp [arcEvent,h0,bit,total_const]
  have hp : 0 < d := by omega
  let N := C*R
  let K := 6*C/d+1
  let f := fun z => (z*d+3*C)/N
  have hn : 0 < N := Nat.mul_pos hc (by omega)
  have hh : 3*C ≤ N := by
    unfold N; rw [Nat.mul_comm C]
    exact Nat.mul_le_mul_right _ (by omega)
  have hl : 2*(3*C) < K*d := by
    rw [← Nat.mul_assoc]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hk : 0 < K := Nat.zero_lt_succ _
  have hv : (d+1)*K ≤ 14*C := by
    have hr' : K*d ≤ 7*C := by
      rw [show K*d=6*C/d*d+d from Nat.succ_mul ..]
      have := Nat.div_mul_le_self (6*C) d; omega
    have := Nat.le_mul_of_pos_right K hp
    rw [Nat.succ_mul,Nat.mul_comm d]; omega
  have fact (i : Nat) (hi : arcEvent C R d i) : N*f i < i*d+3*C+1 ∧ i*d < N*f i+3*C := by
    have hu : (i*d+3*C)%N < 6*C := (of_decide_eq_true hi).2
    have he := Nat.mod_add_div (i*d+3*C) N
    unfold f; omega
  apply Nat.le_trans _ hv
  apply inject_count (fun i => f i*K+i%K)
  · intro i hi _
    have hb : f i < d+1 := by
      unfold f
      rw [Nat.div_lt_iff_lt_mul hn,Nat.succ_mul d,Nat.mul_comm d]
      have hx : i*d < N*d := Nat.mul_lt_mul_of_pos_right hi hp
      omega
    have hb' := Nat.mul_le_mul_right K (Nat.le_of_lt_succ hb)
    rw [Nat.succ_mul]; have := Nat.mod_lt i hk; omega
  · intro i hi j hj h1 h2 he
    have ht : i%K = j%K := by
      simpa only [Nat.mul_add_mod',Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod]
        using congrArg (·%K) he
    have hq : f i = f j := Nat.eq_of_mul_eq_mul_right hk (by omega)
    obtain ⟨ai,bi⟩ := fact _ h1
    obtain ⟨aj,bj⟩ := fact _ h2
    rw [hq] at ai bi
    have se (a b : Nat) (hab : a%K = b%K)
        (ha : N*f j ≤ a*d+3*C) (hb : b*d < N*f j+3*C) : ¬a < b := by
      intro h
      have h1 := Nat.mod_add_div a K
      have h2 := Nat.mod_add_div b K
      rw [hab] at h1
      have h3 : a/K < b/K := Nat.lt_of_mul_lt_mul_left (a := K) (by omega)
      have h4 := Nat.mul_le_mul_left K (show a/K+1 ≤ b/K from h3)
      rw [Nat.mul_succ] at h4
      have h5 := Nat.mul_le_mul_right d (show a+K ≤ b by omega)
      rw [Nat.add_mul] at h5; omega
    have := se i j ht (by omega) bj
    have := se j i ht.symm (by omega) bi
    omega

theorem clash_rate {C R x y : Nat} (hr : 8 ≤ R) (hc : 0 < C)
    (hx : x ≤ C) (hy : y ≤ C) :
    total (C*R) (fun z => bit (clash C R z x y)) ≤ 14*C :=
  arc_rate hr hc (by unfold gap; omega)

/-- Widths for a chunk comparison. C is the coarse hash step.
There are R different colors. -/
structure Spec where
  B : Nat
  w : Nat
  C : Nat
  R : Nat
  hb : 0 < B
  hw : 0 < w
  hc : 0 < C
  hr : 8 ≤ R

namespace Spec

def N (s : Spec) := s.C*s.R
def U (s : Spec) := s.w*(s.w*s.w)
def m (s : Spec) := s.B*s.w
def code (s : Spec) (z x : Nat) := tint s.C s.R z x

theorem rp (s : Spec) : 0 < s.R := by have := s.hr; omega
theorem np (s : Spec) : 0 < s.N := Nat.mul_pos s.hc s.rp
theorem up (s : Spec) : 0 < s.U := Nat.mul_pos s.hw (Nat.mul_pos s.hw s.hw)
theorem mp (s : Spec) : 0 < s.m := Nat.mul_pos s.hb s.hw
theorem code_lt (s : Spec) (z x : Nat) : s.code z x < s.R := Nat.mod_lt _ s.rp

end Spec

end RangeMode.Cross
