module

public import RangeMode.AgCallState

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Fringe
namespace CallState

variable {c : Bulk.Core}

def saturated (s : CallState c) := 2*s.a.B ≤ s.r (user 13)
def first (s : CallState c) := Fine.firstCut s.a.B s.l
def last (s : CallState c) := Fine.finalCut s.a.B s.z

theorem first_le (s : CallState c) (hs : s.saturated) : s.first≤s.last := by
  have hr : s.r (user 13)=min (2*s.a.B) (Fine.inner s.A s.a.B s.l s.z) := s.report.freq
  have hp := s.a.bp
  apply Nat.le_of_not_gt
  intro ht
  have he : ¬Fine.firstCut s.a.B s.l ≤ Fine.finalCut s.a.B s.z := Nat.not_le.mpr ht
  simp only [Fine.inner,Fine.left,Fine.right,ite_eq_right he,empty_peak s.A (Nat.le_refl _),
    Nat.min_zero] at hr
  unfold saturated at hs
  omega

theorem last_lt (s : CallState c) : s.last<s.a.common.Q := by
  rw [s.a.eq_q]
  exact (Nat.div_lt_iff_lt_mul s.a.bp).mpr (Nat.lt_of_le_of_lt s.high s.scale.clock.low)

theorem sat_result (s : CallState c) (hs : s.saturated) :
    s.result = (Fine.call s.a.board s.A.length (Fine.data s.a.board s.A) s.first s.last).val := by
  have h6 : s.r (user 6)=s.a.B := s.report.h6
  have h1 : s.r 1=s.l := s.report.h1
  have h2 : s.r 2=s.z := s.report.h2
  simp only [result,Fine.answer,h6,h1,h2,ite_eq_left (show 2*s.a.B≤_ from hs),Work.charge]
  rfl

theorem low_result (s : CallState c) (hs : s.r (user 13)<2*s.a.B) :
    s.result=⟨s.r (user 12),s.r (user 13)⟩ := by
  have h6 : s.r (user 6)=s.a.B := s.report.h6
  simp only [result,Fine.answer,h6,ite_eq_right (Nat.not_le.mpr hs)]

theorem firstKnown (c : Bulk.Core) : Know (base c) first := by
  have hx : Know (base c) (fun i => i.l) :=
    (Know.reg _ 1 (show 1<32 by decide)).congr (fun i => i.report.h1)
  have hh := (timing c).toScalars
  apply (hx.div hh.B).add hh.room.one
  apply hh.word
  intro i
  have := link_small i.scale
  have := headroom i.a
  have := i.low
  have := i.high
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.div_le_self ..)) (by omega)

theorem lastKnown (c : Bulk.Core) : Know (base c) last := by
  have hy : Know (base c) (fun i => i.z) :=
    (Know.reg _ 2 (show 2<32 by decide)).congr (fun i => i.report.h2)
  exact hy.div (timing c).toScalars.B

end CallState

end RangeMode.AG
