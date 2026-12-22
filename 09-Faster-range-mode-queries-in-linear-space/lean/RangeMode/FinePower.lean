module

public import RangeMode.FineClock

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

variable {n B Q L f : Nat} {r m : Tape}

theorem power (h : Clock n B Q L f) (h4 : r 4=L)
    (h6 : r 6=(L/f).log2) (h7 : r 7=(L/f).log2.log2+1) :
    ∃ v, Keep 5 r v ∧ v 5=B ∧ Exec (cap n) powerCmd r m v m (3+3*L) := by
  let d := (L/f).log2
  let e := (L-d-((d-(d.log2+1))+2*d))/2
  have he : B=2^e := h.formula
  have hn := h.pos
  have hl := h.len
  have hd : d+(d-(d.log2+1)+2*d)≤L := h.narrow
  have ht := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (Nat.ne_of_gt h.rp))
  have hb := Nat.le_trans (Nat.le_mul_of_pos_left B (Nat.pos_of_mul_pos_right
    (Nat.lt_trans hn h.low))) h.high
  let a := put (put r 6 e) 5 1
  have ka : Keep 5 r a := ((Keep.self _ _).edit 6 _).edit 5 _
  obtain ⟨v,kv,hv,ev⟩ := powLoop_spec (r:=a) (m:=m) (x:=1) (d:=e)
    hn (by decide) (by rw [Nat.one_mul,←he]; exact hb) (by simp [a,put]) (by simp [a,put])
  rw [Nat.one_mul,←he] at hv
  refine ⟨v,ka.chain kv,hv,(Exec.seq (assign (z:=e) ?_)
    (.seq (assign (z:=1) ?_) ev)).le ?_⟩
  all_goals simp only [e,d] at *
  all_goals try unfold cap; msimp
  all_goals omega

theorem clock_spec (h : Clock n B Q L f) (h3 : r 3=2^L) (h4 : r 4=L) :
    ∃ v, Keep 5 r v ∧ v 6=B ∧ v 7=Q ∧
      Exec (cap n) (gridCmd f) r m v m (19+9*L) := by
  obtain ⟨a,ka,h6,h7,ea⟩ := logs (m:=m) h h4
  obtain ⟨u,ku,h5,eu⟩ := power (m:=m) h ((ka.eq 4).trans h4) h6 h7
  have k := ka.chain ku
  have h₁ := (k.eq 3).trans h3
  have h₂ : 2^L/B=Q := by rw [← h.log,Nat.mul_div_cancel _ h.bp]
  have h₃ := Nat.le_trans (Nat.le_mul_of_pos_right Q h.bp) h.high
  have hn := h.pos
  refine ⟨put (put u 6 B) 7 Q,(k.edit 6 _).edit 7 _,by simp [put],by simp [put],
    (ea.seq (eu.seq (.seq (assign (z:=B) ?_) (assign ?_)))).le (by omega)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Fine
