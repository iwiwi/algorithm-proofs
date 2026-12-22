module

public import RangeMode.FiberHeader

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

structure Adaptive (p : Panel) where
  S : Nat
  left : Data
  right : Nat → Nat → Nat
  store : Data → Data
  answer : Nat → Nat → Nat → Nat
  fl : ∀ i < p.q, left i < S
  fr : ∀ i < p.q, ∀ a < p.w, right i a < S
  fw : ∀ m, p.valid m → p.valid (store m)
  ok : ∀ m, p.valid m → ∀ i < p.q, answer i (store m (left i))
    (store m (right i (store m (left i)))) = p.get m i

namespace Adaptive
variable {p : Panel}

def run (z : Adaptive p) (m : Data) (hm : p.valid m) : Graph where
  N := p.q
  S := z.S
  u := z.left
  v := fun i => z.right i (z.store m (z.left i))
  fu := z.fl
  fv := fun i hi => z.fr i hi _ (z.fw m hm _)

structure Excess (z : Adaptive p) (k : Nat) (vs : Bag) (a : Data) (es : Bag) : Prop where
  more : vs.length < es.length
  len : es.length < k
  nd : es.Nodup
  ends : ∀ e ∈ es, e < p.q ∧ z.left e ∈ vs ∧ z.right e (a (z.left e)) ∈ vs

def seen (z : Adaptive p) (m : Data) (vs : Bag) : Data :=
  fun i => if i ∈ vs then z.store m i else 0

theorem witness (z : Adaptive p) (m : Data) (hm : p.valid m)
    {k d r : Nat} (hr : 3*r+1 < k) (hd : d*z.S < p.q) (hs : z.S < (d-1)^r) :
    ∃ vs, Short z.S k vs ∧ ∃ es, z.Excess k vs (z.seen m vs) es := by
  apply Classical.byContradiction
  intro bad
  suffices (z.run m hm).Local k from Nat.not_le.mpr hs (Graph.growth this hr hd)
  intro es vs he hl hh
  apply Nat.le_of_not_gt
  intro hv
  let v := vs.filter fun i => decide (i < z.S)
  have hu : v.length ≤ vs.length := List.length_filter_le _ _
  refine bad ⟨v,⟨by omega,fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩,es,
    Nat.lt_of_le_of_lt hu hv,hl,he,?_⟩
  intro e hg
  obtain ⟨h,h₁,h₂⟩ := hh e hg
  have h' : z.left e ∈ v := List.mem_filter.mpr ⟨h₁,decide_eq_true (z.fl _ h)⟩
  refine ⟨h,h',?_⟩
  rw [seen,ite_eq_left h']
  exact List.mem_filter.mpr ⟨h₂,decide_eq_true ((z.run m hm).fv _ h)⟩

theorem readout (z : Adaptive p) {k : Nat} {vs es : Bag} {m : Data} (hm : p.valid m)
    (h : z.Excess k vs (z.seen m vs) es) (e : Nat) (he : e ∈ es) :
    z.answer e (z.seen m vs (z.left e))
      (z.seen m vs (z.right e (z.seen m vs (z.left e)))) = p.get m e := by
  obtain ⟨hh,h₁,h₂⟩ := h.ends _ he
  rw [seen,ite_eq_left h₁] at h₂
  simpa [seen,h₁,h₂] using z.ok m hm e hh

end Adaptive

end RangeMode.Fiber
