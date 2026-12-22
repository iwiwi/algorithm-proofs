module

public import RangeMode.ConcreteTick

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem bigger_spec {A : List Nat} {r m : Tape} (hm : Positions.Correct A (occ A.length m))
    {q t} (ht : t < A.length) (h0 : r 0 = A.length) (h14 : r 14 = t) (h16 : r 16 = q)
    (h13 : r 13 = peak A q t) :
    Change A.length bigger r m (peak A q (t+1)) 4 := by
  by_cases hq : q ≤ t
  · have hb : peak A q t ≤ A.length :=
      Nat.le_trans (slice_count_bound _ _ _) List.count_le_length
    have he : Positions.behind (occ A.length m) q t (peak A q t) = true ↔
        peak A q t < freq A q (t+1) (Positions.key A t) :=
      Positions.behind_iff hm hq ht _
    rw [freq_step hq ht,ite_eq_left rfl] at he
    have hl : LEtest (cap A.length) r m (R 16) (R 14) :=
      ⟨trivial,trivial,by change r 16 ≤ r 14; omega⟩
    have hh := upper A q t (Positions.key A t)
    rw [peak_step hq ht]
    by_cases hx : Positions.behind (occ A.length m) q t (peak A q t) = true
    · have h' := he.mp hx
      obtain ⟨u,ku,hu,hv,hw,eu⟩ :=
        up (m := m) (r := r) (show 0 < A.length by omega) (by omega)
      refine ⟨u,ku,by omega,hv,hw,takeYes (t := 3) hl ?_⟩
      apply use_bwd hm h0 h14 h13 h16 ht hb (k := 1)
      rwa [ite_eq_left hx]
    · have h' := mt he.mpr hx
      refine ⟨r,Keep.self _ _,by omega,rfl,rfl,takeYes (t := 3) hl ?_⟩
      apply use_bwd hm h0 h14 h13 h16 ht hb (k := 1)
      rw [ite_eq_right hx]
      exact Exec.skip.le (by decide)
  · rw [empty_peak A (show t ≤ q by omega)] at h13
    rw [empty_peak A (show t+1 ≤ q by omega)]
    refine ⟨r,Keep.self _ _,h13,rfl,rfl,(takeNo ?_ .skip).le (by decide)⟩
    msimp <;> omega

theorem tick_spec {A : List Nat} {r m : Tape} (hm : Positions.Correct A (occ A.length m))
    {q t} (h0 : r 0 = A.length) (h14 : r 14 = t) (h16 : r 16 = q)
    (row : Bool) (h13 : r 13 = quantity A row q t) :
    Change A.length (tick row) r m (quantity A row q (t+1)) 5 := by
  by_cases ht : t < A.length
  · have hp : Change A.length (if row then bigger else matched) r m
        (quantity A row q (t+1)) 4 := by
      cases row
      · obtain ⟨u,ku,hu,hv,hw,eu⟩ := matched_spec hm ht h14 h16 h13
        exact ⟨u,ku,hu,hv,hw,eu.le (by decide)⟩
      · exact bigger_spec hm ht h0 h14 h16 h13
    obtain ⟨u,ku,hu,hv,hw,eu⟩ := hp
    exact ⟨u,ku,hu,hv,hw,takeNo (by msimp) eu⟩
  · have he : quantity A row q (t+1) = quantity A row q t := by
      cases row
      · dsimp [quantity]
        rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
      · dsimp [quantity]
        by_cases hq : q ≤ t
        · exact peak_clipped hq (by omega)
        · rw [empty_peak A (show t+1 ≤ q by omega),empty_peak A (show t ≤ q by omega)]
    exact ⟨r,Keep.self _ _,h13.trans he.symm,rfl,rfl,(takeYes (by msimp <;> omega) .skip).le
      (by decide)⟩

end RangeMode.Concrete
