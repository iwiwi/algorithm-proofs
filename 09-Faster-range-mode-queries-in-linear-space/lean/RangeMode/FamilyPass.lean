module

public import RangeMode.FamilyStep

@[expose] public section

namespace RangeMode.Family
open Probe Packed Thin Digits Deep

open Deep.Sim

/-- Materialize one word per block. The scalar work sums the w-chunk
rescues only where the lookup actually fails. -/
def pass (p : Sim) (C w : Nat) (pick : Vec) (z : Nat) (m : Mem) (i j : Nat) (S : Vec) : Work Vec :=
  let v := fun r => test p C w m i j z (pick r) (S r)
  ⟨fun r => (v r).val,128+total p.A (fun r => 128+(v r).time)⟩

theorem pass_spec {p : Sim} {C w i j : Nat} {X Y X' Y' : Book} {pick : Vec} {m : Mem} {S : Vec}
    (hw : p.Width w) (hx : p.Fits X) (hy : p.Fits Y)
    (h₁ : (pool p C).Fits X') (h₂ : (pool p C).Fits Y')
    (hx' : Covers p C pick X X') (hy' : Covers p C pick Y Y')
    (hm : Agrees ((pool p C).stepSize w) m ((pool p C).stepImage w X' Y'))
    (hi : i < p.G) (hj : j < p.G) (hs : p.Live (X i) (Y j) S)
    (hsmall : w*w*p.miss (X i) (Y j) S ≤ 1024*p.D) :
    let u := pass p C w pick (p.seedAt w X Y i j) m i j S
    p.Live (X i) (Y j) u.val ∧ 2^w*p.miss (X i) (Y j) u.val ≤ 6*p.D ∧
    (w = p.t → p.Equal (X i) (Y j) u.val) ∧
    u.time ≤ 128+66000*p.A := by
  let z := p.seedAt w X Y i j
  let u := pass p C w pick (p.seedAt w X Y i j) m i j S
  have he (r : Nat) (hr : r < p.A) := test_ok hw h₁ h₂ hx' hy' hm hi hj hr (hs.bound _ hr)
  have hv (r : Nat) (hr : r < p.A) :
      u.val r = p.shrink w z (X i) (Y j) S r := (he r hr).1
  have hu := live_next hs w z
  refine ⟨⟨fun r hr => by change u.val _ < _; rw [hv r hr]; exact hu.bound r hr,
    fun r hr a ha e => by change marked (u.val _) _ = _; rw [hv r hr]; exact hu.covers _ hr _ ha e⟩,
    ?_,?_,?_⟩
  · have hd : p.miss (X i) (Y j) u.val =
        p.miss (X i) (Y j) (p.shrink w z (X i) (Y j) S) :=
      total_congr fun r hr => by rw [hv r hr]
    rw [hd]
    exact shrunk (hx i hi) (hy j hj) hw.hi S
  · intro e r hr a ha
    rw [hv r hr,e]
    exact last hs z r hr a ha
  · let f := fun r => 128+(test p C w m i j z (pick r) (S r)).time
    let g := fun r => dist p.t (S r) (segment p.t r (X i)) (segment p.t r (Y j))
    have hb (r : Nat) (hr : r < p.A) : f r*p.t ≤ 384*p.t + (64*w*w)*g r := by
      have hd := Nat.le_trans (he r hr).2 (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (p.dist_le w z (X i) (Y j) S r)) _)
      unfold f g z; rw [Nat.add_mul]; omega
    have hh := total_le hb
    rw [Corner.sum_times,total_add _ (fun _ => 384*p.t),total_const _ (384*p.t),total_scale,Nat.mul_left_comm p.A 384,
      Nat.mul_assoc 64 w w,Nat.mul_assoc 64] at hh
    change w*w*total p.A g ≤ 1024*(p.A*p.t) at hsmall
    change 128+total p.A f ≤ _
    apply Nat.add_le_add_left
    apply Nat.le_of_mul_le_mul_right _ p.ht
    rw [Nat.mul_assoc]; omega

end RangeMode.Family
