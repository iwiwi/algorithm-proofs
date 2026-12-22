module

public import RangeMode.AgOrdinaryService

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- The deployed schedule has the advertised order of magnitude in
both directions. The lower inequality is about the scale B, not about
the runtime of any request. -/
theorem lower_scale {n : Nat} (hn : 0<n) (h : Above n) :
    n*((n.log2+1).log2+1) ≤ 6*(parameter n)^2*(n.log2+1)^4 := by
  let L := n.log2+1
  let a := (Fine.plan Bulk.standard L h).val
  have hs : Fine.Linked Bulk.standard n a := Fine.link hn h
  have hb : a.B=parameter n := hs.clock.formula
  have ht : a.t≤L := by
    have hx : a.q+a.b=L := hs.schedule.top
    have := a.ample; omega
  have hj : L.log2+1≤3*a.r := by
    have hr : L≤a.t*a.t := (Fine.plan Bulk.standard L h).property.2.2.2.2.2
    have hz := Nat.le_trans (Nat.log2_self_le (show L≠0 by unfold L; omega)) hr
    rw [a.eq,←Nat.pow_add] at hz
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hz
    have := a.big; omega
  have hu : a.w*(L.log2+1)≤3*a.t := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ hj)
    rw [Nat.mul_left_comm,Nat.mul_comm a.w]
    exact Nat.mul_le_mul_left _ a.capacity
  have hm : n≤a.Q*a.B := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.le_of_eq hs.clock.log.symm)
  change n*(L.log2+1) ≤ 6*(parameter n)^2*L^4
  rw [←hb]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hm)
  rw [←a.eqQ,show a.V*a.t*(a.w*a.t^2)*a.B*(L.log2+1)=
    (a.V*a.B)*(a.t*a.t^2)*(a.w*(L.log2+1)) by ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hs.limit)
    (Nat.mul_le_mul ht (Nat.pow_le_pow_left ht 2))) (Nat.le_trans hu (Nat.mul_le_mul_left _ ht)))
  rw [show 6=2*3 from rfl,Nat.pow_two a.B,show L^4=(L*L^2)*L by
    rw [Nat.pow_succ _ 3,Nat.pow_succ']]
  exact Nat.le_of_eq (by ac_rfl)

theorem scale_bounds : ∃ R : Nat, 0<R ∧ ∀ n, 0<n →
    let L := n.log2+1
    let J := L.log2+1
    n*J≤R*(parameter n)^2*L^4 ∧ (parameter n)^2*L^4≤R*n*J := by
  obtain ⟨K,hK⟩ := above_cutoff
  obtain ⟨D,hD⟩ := finite_bound (fun n => n*((n.log2+1).log2+1)) (2^K)
  obtain ⟨C,hC⟩ := param_rate
  refine ⟨C+D+6,Nat.succ_pos _,fun n hn => ⟨?_,rate_sub
    (Nat.le_refl _) (by omega) (hC n hn)⟩⟩
  rcases Nat.lt_or_ge n (2^K) with hs|hs
  · exact Nat.le_trans (hD n hs) (Nat.le_trans (by omega : D≤C+D+6)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (parameter_pos _)))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))))
  exact Nat.le_trans (lower_scale hn ((hK _ hn).mpr hs))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end RangeMode.AG
