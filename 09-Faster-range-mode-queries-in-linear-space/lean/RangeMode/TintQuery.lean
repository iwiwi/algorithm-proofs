module

public import RangeMode.TintTape

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

theorem query_ok {x : Job} {p : Kit} {s : Vec} {a b v : Mem}
    (h : x.good p) (hs : Works x p s) (hm : Data x p s a b v) (g : Vec) :
    let y := query p a b v s g
    y.time ≤ 5300000000*p.B ∧
    ∀ k < p.span, x.F k → p.shared x.S x.T x.X x.Y k → g k ≤ g y.val := by
  have hh i hi := one h hs hm g i hi
  constructor
  · have he := total_le (fun i hi => (hh i hi).1)
    rw [total_scale,total_scale] at he
    have ht := Nat.le_trans he (Nat.mul_le_mul_left _ hs.2)
    have hv : total p.groups (fun i => (single p a b v s g i).time) ≤ 5242880000*p.B := by
      apply Nat.le_of_mul_le_mul_left _ p.tp
      apply Nat.le_trans ht
      rw [Nat.mul_comm p.B p.t,Nat.mul_left_comm p.t 5242880000,← Nat.mul_assoc]
      exact Nat.le_refl _
    have := p.count_le; have := p.bp
    simp only [query,race]; omega
  intro k hk hf he
  obtain ⟨i,hi,j,hj,ho,hy⟩ := Bundle.hit hk he
  have hu := (hh i hi).2 j hj hy (Kit.present hj (by rw [ho]; exact hf))
  have hv := Nat.le_trans hu (race_ok g (single p a b v s g) p.gp i hi)
  change g ((p.bins x.S x.X i).key j) ≤ _ at hv
  rwa [ho] at hv

theorem simultaneous {p : Kit} {R L i : Nat} {jobs : Nat → Job} (hr : Range p R L)
    (hi : i < R) (h : (jobs i).good p)
    {a b v : Mem} (hm : Data (jobs i) p (seed p R jobs) a b v) (g : Vec) :
    let x := jobs i
    let y := query p a b v (seed p R jobs) g
    y.time ≤ 5300000000*p.B ∧
    ∀ k < p.span, x.F k → p.shared x.S x.T x.X x.Y k → g k ≤ g y.val :=
  query_ok h (selected hr hi h) hm g

end RangeMode.Tint
