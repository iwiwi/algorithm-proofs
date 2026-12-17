module

public import Sorting.Pooling.SlicePrice

@[expose] public section

/-!
# Coordinates of the initial labels after a priced subdivision
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
variable {Z h δ B E γ ρ : ℝ} {i : ℕ} {p : Start h} {s : Setup Z h}
  {F : ℕ → ℝ} {z t : Span}

theorem Valid.minLen (hv : Valid Z p) : 1/4096 ≤ left p.2 := (mem_filter.mp hv.2.2.1).2

theorem Valid.nominal (s : Setup Z h) (hv : Valid Z p) (hi : i < depth p) :
    (s.out p i).2.1.x = endpoint p i := by
  apply Pt.put_ok
  · have ht : (i:ℝ)+1/2 ≤ depth p := by
      have he := Nat.cast_le (α := ℝ) |>.mpr hi
      rw [Nat.cast_succ] at he
      linarith
    have hp : p.2.2.2.x ≤ p.2.2.2.x+width h := le_add_of_nonneg_right s.wp.le
    have hu := mul_le_mul ht hp (p.2.2.2.nn s.wp) (Nat.cast_nonneg _)
    unfold endpoint
    have he : 2*((depth p:ℝ)*(p.2.2.2.x+width h)) ≤ p.1.x := hv.2.2.2
    linarith only [he,hu,hv.1.1]
  · apply lt_of_le_of_lt (sub_le_self _ (mul_nonneg (by positivity) (p.2.2.2.nn s.wp)))
    exact p.1.lt s.hp
  · obtain ⟨k,hk⟩ := p.2.2.2.aligned
    apply p.1.aligned.sub
    rw [hk,width]
    refine ⟨(128*(i:ℤ)+64)*k,?_⟩
    push_cast
    ring

theorem slice_approx (h : Reward (depth p) F E) (hi : i ≤ depth p)
    (hz : Begun δ p z) (hs : Ready B z) :
    |-Jitter.edge z.rev (depth p) F i-(p.1.x-i*p.2.2.2.x)| ≤ 6*δ+E := by
  let w := (i:ℝ)/depth p
  have hw : In01 w := Tourney.step_mem h.count hi
  have he : w * left p.2 = (i:ℝ)*p.2.2.2.x := by
    change (i:ℝ)/depth p*((depth p:ℝ)*_) = _
    rw [←mul_assoc,div_mul_cancel₀ _ h.cast_pos.ne']
  have h₁ : |(Reward.edge (depth p) F i-w)*z.len| ≤ E := by
    rw [abs_mul,abs_of_pos z.pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ready_len hs)).trans
      ((h.deviation hi).trans (mul_le_of_le_one_right h.E_nn hw.2))
  have h₂ : |w*(z.len-left p.2)| ≤ 4*δ := by
    rw [abs_mul,abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans hz.2
  rw [Jitter.edge,Span.rev_len,show z.rev.lo = -z.hi from rfl,abs_le]
  constructor <;> linarith only [he,(abs_le.mp hz.1).1,(abs_le.mp hz.1).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem slices_fit (s : Setup Z h) (hv : Valid Z p) (hz : Begun δ p z) (hs : Ready B z)
    (he : 6*δ+E ≤ γ) (hw : Reward (depth p) F E) (hi : i < depth p)
    (hl : t.lo = -Jitter.edge z.rev (depth p) F (i+1))
    (hh : t.hi = -Jitter.edge z.rev (depth p) F i) :
    Fits γ ρ (init (s.out p i)) t := by
  have h₁ := (slice_approx hw hi hz hs).trans he
  have h₂ := (slice_approx hw hi.le hz hs).trans he
  simp only [Fits,limit,init,IsEmpty.exists_iff,ite_false]
  change |t.lo-lo (s.out p i).2.1.x p.2.2.2.x 0| ≤ γ ∧
    |t.hi-Fold.hi (s.out p i).2.1.x p.2.2.2.x 0| ≤ γ
  rw [hv.nominal s hi,hl,hh,lo,Fold.hi,span,endpoint]
  rw [Nat.cast_succ] at h₁
  constructor
  · convert h₁ using 2
    ring
  · convert h₂ using 2
    ring

end
end Sorting.Pooling.Fold
