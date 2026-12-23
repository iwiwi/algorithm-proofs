module

public import Convolution.Flow.Samples

@[expose] public section
set_option autoImplicit false

/-! Count just the readings retained by the stream. An address either
accounts for one required row or is charged to a fixed incidence. -/

namespace MSSC

theorem count_reads (m a b t : Nat) {c : Code} (hc : c.length = m) :
    mass (selected m b t c) (fun r => ((cube t).filter (Probe.accepted a b c r)).length) =
      mass (cube t) (fun v => mass (requestedRows m a b)
        (fun r => hit (move c v r = r))) := by
  have hm (r : Pair) : ((cube t).filter (Probe.accepted a b c r)).length =
      mass (cube t) (fun v => hit (eligible a b (move c v r,[]))) := by
    rw [← Nat.mul_one (List.length _),← mass_const,mass_filter]
    rfl
  simp only [hm]
  rw [mass_swap,mass_swap (cube t) (requestedRows ..)]
  apply Eq.trans (b := mass (requestedRows m a b)
    (fun r => mass (cube t) (fun v => hit (leads c t (move c v r)))))
  · rw [mass_swap (requestedRows m a b)]
    apply mass_congr
    intro v _
    rw [selected,leaders,requestedRows,mass_filter,mass_filter,mass_filter]
    rw [← mass_perm (move_perm hc v) (fun r =>
      if eligible a b (r,[]) then hit (leads c t (move c v r)) else 0),mass_map]
    apply mass_congr
    intro r hr
    rw [move_twice hc hr]
    by_cases h : eligible a b (move c v r,[])
    · have hb : broad b r := eligible_broad h
      simp [hb,h,hit]
    · simp [h,hit]
  · exact mass_congr fun _ hr => leader_count hc (List.mem_filter.mp hr).1 _

theorem few_reads (d : SplitPlan) (t : Nat) :
    mass (selected d.m d.B t (matrix d.m t))
      (fun r => ((cube t).filter (Probe.accepted d.A d.B (matrix d.m t) r)).length) ≤
      d.filtered + 2^t * ((d.m+1)*2^d.m) := by
  rw [count_reads _ _ _ _ (matrix_length ..),mass_others]
  apply Nat.add_le_add
  · apply Nat.le_trans (mass_bound (b := 1) ?_) (by simpa using requested_le d)
    intro r _
    unfold hit
    split <;> decide
  · apply Nat.le_trans _ (matrix_fix d.m t)
    apply mass_le
    intro v _
    rw [requestedRows,mass_filter,← fixed_count ((shift_length _ v).trans (matrix_length d.m t))]
    apply mass_le
    intro r _
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

end MSSC
