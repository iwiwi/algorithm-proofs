module

public import RangeMode.TintRaw

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

def label (p : Kit) (m Y : Vec) (c : Nat) : Vec :=
  fun k => (Y k+c)%m (k/p.width)

def Raw.job (x : Raw) (p : Kit) (m : Vec) : Job :=
  ⟨x.S,x.T,x.F,label p m x.X 0,label p m x.Y x.c⟩

def blend (p : Kit) (R : Nat) (jobs : Nat → Raw) :=
  fun i => (jobs i).job p (schedule p R jobs)

def assn (p : Kit) (R : Nat) (jobs : Nat → Raw) := seed p R (blend p R jobs)

theorem hit {x : Raw} {k : Nat} (p : Kit) (m : Vec) (h : x.hit k) :
    p.shared x.S x.T (label p m x.X 0) (label p m x.Y x.c) k := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨h₁,decide_eq_true
    (by simp only [label,Nat.add_zero,of_decide_eq_true h₂])⟩

theorem hits {p : Kit} {x : Raw} {m : Vec} (h : Legal p m) :
    weight p.span (p.shared x.S x.T (label p m x.X 0) (label p m x.Y x.c)) ≤
      weight p.span x.hit+weight p.span (x.error p m) := by
  unfold weight
  rw [← total_add]; apply total_le; intro k _
  cases hu : p.shared x.S x.T (label p m x.X 0) (label p m x.Y x.c) k with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨hh,he⟩ := Bool.and_eq_true_iff.mp hu
    have hv := of_decide_eq_true he
    have hb (a : Nat) : a%m (k/p.width) < p.base :=
      Nat.lt_trans (Nat.mod_lt _ (h _).1) (h _).2
    rw [label,label,Nat.add_zero,Nat.mod_eq_of_lt (hb _),Nat.mod_eq_of_lt (hb _)] at hv
    by_cases hx : x.Y k + x.c = x.X k
    · have : x.hit k := Bool.and_eq_true_iff.mpr ⟨hh,decide_eq_true hx⟩
      rw [this]; omega
    have : x.error p m k := decide_eq_true ⟨hv.symm,hx⟩
    rw [this]; omega

theorem allowed {p : Kit} {R L l i : Nat} {jobs : Nat → Raw} (h : Range p R L)
    (hi : i < R) (hg : Register l p.t) (hj : (jobs i).Good p l) :
    (blend p R jobs i).good p := by
  refine ⟨hj.manyS,hj.manyT,hj.few,?_⟩
  apply Nat.le_trans (hits (x := jobs i) (legal p R jobs))
  have := errors h hi hg hj
  have := hj.small; omega

theorem accurate {p : Kit} {R L l i : Nat} {jobs : Nat → Raw} (h : Range p R L)
    (hi : i < R) (hg : Register l p.t) (hj : (jobs i).Good p l)
    {a b v : Mem} (hm : Data (blend p R jobs i) p (assn p R jobs) a b v) (g : Vec) :
    let x := jobs i
    let y := query p a b v (assn p R jobs) g
    y.time ≤ 5300000000*p.B ∧
      ∀ k < p.span, x.F k → x.hit k → g k ≤ g y.val := by
  obtain ⟨ht,hx⟩ := simultaneous h hi (allowed h hi hg hj) hm g
  exact ⟨ht,fun _ hk hf he => hx _ hk hf (hit _ _ he)⟩

end RangeMode.Tint
