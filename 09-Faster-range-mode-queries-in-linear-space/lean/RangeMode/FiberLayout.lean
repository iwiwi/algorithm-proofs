module

public import RangeMode.FiberAddress

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

structure Layout where
  t : Nat
  s : Nat
  k : Nat
  u : Nat
  w : Nat
  fit : s ≤ t
  kp : 0 < k
  wp : 1 < w
  hit : Nat → Nat → Prop
  label : ∀ x < k, ∃ b < u, hit x b
  neg : Nat → Bool

namespace Layout

def slots (z : Layout) := z.t^z.s*z.k^(z.t-z.s)*z.u^z.s

def loc (z : Layout) (x : Nat) (J : Bag) (y : Data) :=
  pair (z.u^z.s) (pair (z.k^(z.t-z.s)) (mask z.t J)
    (word z.k (lane z.k x) (surviving z.t J))) (word z.u y J)

def Uses (z : Layout) (x a : Nat) := ∃ (J : Bag) (y : Data), Legal z.t z.s J ∧
  (∀ i, y i < z.u) ∧ (∀ i ∈ J, z.hit (lane z.k x i) (y i)) ∧ z.loc x J y = a

noncomputable def entry (z : Layout) (x a : Nat) : Int := by
  classical
  exact if z.Uses x a then (if z.neg a then -1 else 1) else 0

theorem location {z : Layout} (x : Nat) {J : Bag} {y : Data} (h : Legal z.t z.s J)
    (hy : ∀ i, y i < z.u) : z.loc x J y < z.slots := by
  apply pair_lt
  · apply pair_lt
    · simpa only [h.len] using mask_lt h.bound
    · rw [← remaining h]; exact word_lt (fun _ => Nat.mod_lt _ z.kp) _
  · simpa only [h.len] using word_lt hy J

theorem specific {z : Layout} {x v : Nat} {J : Bag} {y : Data} (h : Legal z.t z.s J)
    (hy : ∀ i, y i < z.u) (hv : z.entry v (z.loc x J y) ≠ 0) :
    Same z.k (surviving z.t J) x v := by
  have hh : z.Uses v (z.loc x J y) := by
    apply Classical.byContradiction; intro he
    apply hv; rw [entry,ite_eq_right he]
  obtain ⟨K,y',hg,hu,_,he⟩ := hh
  have h₁ : word z.u y J < z.u^z.s := by simpa only [h.len] using word_lt hy J
  have h₂ : word z.u y' K < z.u^z.s := by simpa only [hg.len] using word_lt hu K
  have hw (a : Nat) {I : Bag} (hs : Legal z.t z.s I) :
      word z.k (lane z.k a) (surviving z.t I) < z.k^(z.t-z.s) := by
    rw [← remaining hs]; exact word_lt (fun _ => Nat.mod_lt _ z.kp) _
  have ha := congrArg (fun i => i/z.u^z.s) he
  simp only [loc,pair_fst h₁,pair_fst h₂] at ha
  have hb := congrArg (fun i => i/z.k^(z.t-z.s)) ha
  simp only [pair_fst (hw x h),pair_fst (hw v hg)] at hb
  have hk : K=J := mask_eq hg.bound h.bound (hg.len.trans h.len.symm) hb
  subst K
  have hc := congrArg (fun i => i%z.k^(z.t-z.s)) ha
  simp only [pair_snd (hw x h),pair_snd (hw v hg)] at hc
  exact word_eq (fun _ => Nat.mod_lt _ z.kp) (fun _ => Nat.mod_lt _ z.kp) hc.symm

end Layout

end RangeMode.Fiber
