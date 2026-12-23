module

public import Fast.Restricted

@[expose] public section
namespace Fast.Shift
open Inv Inv.RAM Fast.Arith

variable {a : Inv.Scale} {m u v : Heap} {i x y k t : ℕ} {r : Tape} {e f : E} {p : Code}

theorem translated_cell (b : Bank) (h : i < cells a) : i+reserve b < capacity a := by
  have := reserve_le b
  unfold cells Inv.Scale.s at h
  unfold capacity
  omega

theorem translated_address (b : Bank) (h : i < cells a) (e' : Fits a r v e i) :
    Fits a r v (address b e) (i+reserve b) :=
  e'.add (constant ((reserve_le b).trans (by decide))) (small (by
    have := Fsmall a
    have := reserve_le b
    unfold cells Inv.Scale.s at h
    omega))

theorem Sim.wrote (h : Sim a m v) (hi : i < cells a) (b : Bank) (x : ℕ) :
    Sim a (wr m b i x) (wr v b (i+reserve b) x) := by
  constructor
  · intro c j hj
    by_cases hb : c=b
    · subst c
      rw [wr_self,wr_self]
      by_cases he : i=j
      · subst i; rw [put_eq, put_eq]
      rw [put_ne (by omega),put_ne (Ne.symm he)]
      exact h.data _ _ hj
    rw [wr_other hb,wr_other hb]
    exact h.data _ _ hj
  constructor
  · by_cases hb : (10:Bank)=b
    · subst b
      rw [wr_self,put_ne (by simp [reserve])]
      exact h.squares.key
    rw [wr_other hb]; exact h.squares.key
  intro j hj
  by_cases hb : (30:Bank)=b
  · subst b
    rw [wr_self,put_ne (by simp +decide [reserve]; omega)]
    exact h.squares.values j hj
  rw [wr_other hb]; exact h.squares.values j hj

theorem op_eval (h : Squares a v) (op : Op) (he : Fits a r v e x) (hf : Fits a r v f y)
    (ok : op.ok (wide a) y) (hw : op.act x y < 2^wide a) :
    Fits a r v (opE op e f) (op.act x y) := by
  have e1 := Eval.bin (op:=op) he hf ok hw
  cases op
  case mul => exact times_eval (i:=128) h he hf (by rw [full]; exact hf.word) hw
  all_goals exact e1

theorem expr_eval (h : Sim a m v) (g : Check a r m e x) : Fits a r v (expr e) x := by
  induction g with
  | lit hx => exact .lit hx
  | reg hx => exact .reg hx
  | @read b e i _ hi hx ih =>
    exact (translated_address b hi ih).load (translated_cell b hi) (h.data _ _ hi) hx
  | bin he hf hv hw ih ik => exact op_eval h.squares _ ih ik hv hw

theorem simulate (hr : Run (wide a) (cells a) p r m u t) (hw : weight p < k) (hs : Sim a m v) :
    ∃ z, Run (wide a) (capacity a) (lower p) r v z (k*t) ∧ Sim a u z :=
  Expansion.run opE (Sim a) translated_cell translated_address Sim.wrote expr_eval hr hw hs

theorem compile_run {xs : List ℕ} {w : Heap}
    (ha : a=scale xs.length) (hr : Run (wide a) (cells a) p (init xs.length) (start xs) w t) :
    ∃ v, Run (wide a) (capacity a) (compile p) (init xs.length) (start xs) v
       (350*a.N+(weight p+1)*t+1) ∧ v 1 0=w 1 0 := by
  obtain ⟨u,hu,su⟩ := startup_run ha
  obtain ⟨v,hv,sv⟩ := simulate hr (Nat.lt_succ_self _) su
  exact ⟨v,hu.seq hv,by simpa +decide [reserve] using sv.data 1 0 (zero_cell a)⟩

end Fast.Shift
