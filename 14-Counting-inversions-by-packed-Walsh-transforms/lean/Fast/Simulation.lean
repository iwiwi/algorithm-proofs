module

public import Fast.Lower

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

/-- The original memory image and the two generated lookup tables coexist. -/
structure Sim (a : Inv.Scale) (m v : Heap) : Prop where
  data : Agrees a m v
  tables : Tables a v

variable {a : Inv.Scale} {m u v z : Heap} {b : Bank} {i x y k t : ℕ}
  {r : Tape} {e f : E} {p : Code}

theorem reserve_le (b : Bank) : reserve b ≤ 1 := by unfold reserve; split <;> omega

theorem translated_cell (b : Bank) (h : i < a.s) : i+reserve b < cells a := by
  have := reserve_le b
  unfold cells
  omega

theorem translated_address (b : Bank) (h : i < a.s) (e' : Check a r v e i) :
    Check a r v (address b e) (i+reserve b) :=
  e'.add (constant ((reserve_le b).trans (by decide))) (small (by
    have := BF a
    rw [B_eq] at this
    have := reserve_le b
    omega))

theorem Sim.wrote (h : Sim a m v) (hi : i < a.s) (b : Bank) (x : ℕ) :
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
      exact h.tables.key
    rw [wr_other hb]; exact h.tables.key
  · intro j hj
    by_cases hb : (28:Bank)=b
    · subst b
      rw [wr_self,put_ne (by simp +decide [reserve,B_eq]; omega)]
      exact h.tables.lengths j hj
    rw [wr_other hb]; exact h.tables.lengths j hj
  intro j hj
  by_cases hb : (29:Bank)=b
  · subst b
    rw [wr_self,put_ne (by simp +decide [reserve,B_eq]; omega)]
    exact h.tables.reciprocals j hj
  rw [wr_other hb]; exact h.tables.reciprocals j hj

theorem op_eval (h : Tables a v) (op : Op) (he : Check a r v e x) (hf : Check a r v f y)
    (hx : x < 2^a.w) (hy : y < 2^a.w) (ok : op.ok a.w y) (hw : op.act x y < 2^a.w) :
    Check a r v (opE op e f) (op.act x y) := by
  have ok' : op.ok (wide a) y := by
    cases op <;> first | exact ok | exact Nat.lt_of_lt_of_le ok (wwide a)
  have e1 := Eval.bin (op:=op) he hf ok' (grows a hw)
  cases op
  case div => exact divide_eval h he hf hx hy ok
  case rem => exact remain_eval h he hf hx hy ok
  all_goals exact e1

theorem expr_eval (h : Sim a m v) (g : Eval a.w a.s r m e x) :
    Check a r v (expr e) x := by
  induction g with
  | lit hx => exact .lit (grows a hx)
  | reg hx => exact .reg (grows a hx)
  | @read b e i _ hi hx ih =>
    exact (translated_address b hi ih).load (translated_cell b hi)
      (h.data _ _ hi) (grows a hx)
  | bin he hf hv hw ih ik => exact op_eval h.tables _ ih ik he.word hf.word hv hw

theorem simulate (hr : Run a.w a.s p r m u t) (hw : weight p < k) (hs : Sim a m v) :
    ∃ z, Run (wide a) (cells a) (lower p) r v z (k*t) ∧ Sim a u z := by
  exact Expansion.run opE (Sim a) translated_cell translated_address Sim.wrote
    expr_eval hr hw hs

end Fast.Arith
