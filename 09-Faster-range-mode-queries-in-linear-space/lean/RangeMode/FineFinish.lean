module

public import RangeMode.FineDispatch

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

def queryCmd := dispatch ;;ₘ cond (K 2*R 6) (R 13) (Concrete.empty ;;ₘ finish) finish

def allowance (A : List Nat) (B l z : Nat) :=
  40+308*B + if 2*B≤inner A B l z then 148*(z-l) else 0

variable {A : List Nat} {B Q l z : Nat} {m r : Tape}

theorem complete (h : Shape A.length B Q) (hm : Book A B Q m)
    (hl : l<z) (hz : z≤A.length) (hr : Report A B l z r)
    {b : Best} (hw : Holds b r) (ho : Opt A (left B l z) (right B l z) b) :
    ∃ u, Exact A l z (u 0) ∧ Exec (cap A.length) finish r m u m (20+296*B) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := region h.bp hl
  obtain ⟨u,hu,e⟩ := finish_spec hm.pos ha hb hc hz hl hr.h0 hr.h1 hr.h2 hr.h10 hr.h11 hw ho
  exact ⟨u,hu,e.le (by omega)⟩

theorem solve (h : Shape A.length B Q) (hm : Book A B Q m)
    (hl : l<z) (hz : z≤A.length) (h0 : r 0=A.length) (h1 : r 1=l) (h2 : r 2=z) :
    ∃ u, Exact A l z (u 0) ∧ Exec (cap A.length) queryCmd r m u m (allowance A B l z) := by
  obtain ⟨a,ha,ea⟩ := dispatch_spec h hm hl hz h0 h1 h2
  have hp := h.high
  have hn := h.pos
  have hq : 0<Q := Nat.pos_of_mul_pos_right (Nat.lt_trans h.pos h.low)
  have hb := Nat.le_trans (Nat.le_mul_of_pos_left B hq) hp
  have h6 := ha.h6
  have h13 := ha.freq
  by_cases ht : 2*B≤inner A B l z
  · let v := put (put (put (put a 10 l) 11 l) 12 0) 13 0
    have h1' := ha.h1
    have ee : Exec (cap A.length) Concrete.empty a m v m 4 := by
      refine .seq (assign (z:=l) ?_) (.seq (assign (z:=l) ?_)
        (.seq (assign (z:=0) ?_) (assign ?_)))
      all_goals unfold cap; msimp <;> omega
    have ho : Opt A l l ⟨0,0⟩ := ⟨Nat.zero_le _,(empty_peak A (Nat.le_refl _)).symm⟩
    obtain ⟨u,hu,eu⟩ := finish_spec (r:=v) hm.pos (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_of_lt hl) hz hl ha.h0 ha.h1 ha.h2 (by simp [v,put]) (by simp [v,put])
      (by simp [Holds,v,put]) ho
    refine ⟨u,hu,(ea.seq (takeYes ?_ (ee.seq eu))).le ?_⟩
    · unfold cap; msimp <;> omega
    rw [allowance,ite_eq_left ht]; omega
  have ho : Opt A (left B l z) (right B l z) ⟨a 12,a 13⟩ :=
    ⟨ha.fits,h13.trans (Nat.min_eq_right (by omega))⟩
  obtain ⟨u,hu,eu⟩ := complete h hm hl hz ha ⟨rfl,rfl⟩ ho
  refine ⟨u,hu,(ea.seq (takeNo ?_ eu)).le ?_⟩
  · unfold cap; msimp <;> omega
  rw [allowance,ite_eq_right ht]; omega

theorem retain (h : Shape A.length B Q) (hm : Book A B Q m) {v : Tape}
    (hk : Keep (12*A.length) m v) : Book A B Q v := by
  have := h.pos
  refine ⟨pos_keep hm.pos hk (by omega),(hk _ (by omega)).trans hm.header,?_⟩
  intro i hi
  have hp := (shape_bound h hi).2.1
  rw [addr_step] at hp
  have := h.bp
  exact (hm.rows _ hi).keep hk (by omega)

end RangeMode.Fine
