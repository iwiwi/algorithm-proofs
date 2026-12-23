module

public import Inv.Entries

@[expose] public section
namespace Inv.RAM

open E

/-- Five updates in a fixed order. The crossing count is written first. -/
def stores (c l h x y : E) : Code :=
  .store 5 (.reg 9) c ▷ .store 6 (.reg 9) l ▷ .store 7 (.reg 9) h ▷
    .store 8 (.reg 9) x ▷ .store 9 (.reg 9) y

def emptyCode : Code := stores 0 0 0 0 0

def lowCode : Code :=
  stores (read 5 (reg 10)) (read 6 (reg 10) + 1) (read 7 (reg 10))
    (reg 11 + reg 4 * read 8 (reg 10)) (read 9 (reg 10))

def highCode : Code :=
  stores (read 5 (reg 10) + read 6 (reg 10)) (read 6 (reg 10)) (read 7 (reg 10) + 1)
    (read 8 (reg 10)) (reg 11 - reg 7 + reg 4 * read 9 (reg 10))

variable {q : Scale} {r : Tape} {m : Heap} {i j a x : Nat} {e : Entry}

theorem runStores {c l h u v : E} {t : Nat} (hi : i < q.s) (ri : r 9 = i)
    (hc : Eval q.w q.s r m c e.cost)
    (hl : Eval q.w q.s r (wr m 5 i e.cost) l e.lc)
    (hh : Eval q.w q.s r (wr (wr m 5 i e.cost) 6 i e.lc) h e.hc)
    (hu : Eval q.w q.s r (wr (wr (wr m 5 i e.cost) 6 i e.lc) 7 i e.hc) u e.lw)
    (hv : Eval q.w q.s r (wr (wr (wr (wr m 5 i e.cost) 6 i e.lc) 7 i e.hc) 8 i e.lw) v e.hw)
    (ht : c.cost + l.cost + h.cost + u.cost + v.cost + 14 ≤ t) :
    Run q.w q.s (stores c l h u v) r m (emit m i e) t := by
  have p (m : Heap) : Eval q.w q.s r m (reg 9) i := .regEq ri (q.addr hi)
  refine Run.more (.seq (.store (p _) hi hc)
    (.seq (.store (p _) hi hl) (.seq (.store (p _) hi hh)
      (.seq (.store (p _) hi hu) (.store (p _) hi hv))))) ?_
  simp only [E.cost]
  omega

theorem runEmpty (hi : i < q.s) (ri : r 9 = i) :
    Run q.w q.s emptyCode r m (emit m i .zero) 40 :=
  runStores hi ri .zero .zero .zero .zero .zero (by decide)

theorem runLow (hi : i < q.s) (hj : j < q.s) (hx : x < q.R)
    (ri : r 9 = i) (rj : r 10 = j) (rx : r 11 = x) (hr : r 4 = q.R)
    (he : peek m j = e) (fit : e.Fits q) (next : (e.pushLow q.R x).Fits q) :
    Run q.w q.s lowCode r m (emit m i (e.pushLow q.R x)) 40 := by
  have pj (z : Heap) : Eval q.w q.s r z (reg 10) j := .regEq rj (q.addr hj)
  have pe : m 5 j = e.cost := congrArg Entry.cost he
  have pl : m 6 j = e.lc := congrArg Entry.lc he
  have ph : m 7 j = e.hc := congrArg Entry.hc he
  have pu : m 8 j = e.lw := congrArg Entry.lw he
  have pv : m 9 j = e.hw := congrArg Entry.hw he
  apply runStores hi ri
  · exact (pj _).load hj pe fit.costWord
  · exact ((pj _).load hj (by simp +decide [pl]) fit.lcWord).add (.one (q := q)) next.lcWord
  · exact (pj _).load hj (by simp +decide [ph, Entry.pushLow]) fit.hcWord
  · apply (Eval.regEq rx (q.small (Nat.le_trans (Nat.le_of_lt hx) q.rn))).add _ next.lwWord
    exact (Eval.regEq hr (q.small q.rn)).mul
      ((pj _).load hj (by simp +decide [pu]) fit.lwWord)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) next.lwWord)
  · exact (pj _).load hj (by simp +decide [pv, Entry.pushLow]) fit.hwWord
  · decide

theorem runHigh (hi : i < q.s) (hj : j < q.s) (hx : x < q.R) (ha : a < q.R)
    (ri : r 9 = i) (rj : r 10 = j) (rx : r 11 = x) (hr : r 4 = q.R) (ra : r 7 = a)
    (he : peek m j = e) (fit : e.Fits q) (next : (e.pushHigh q.R a x).Fits q) :
    Run q.w q.s highCode r m (emit m i (e.pushHigh q.R a x)) 40 := by
  have pj (z : Heap) : Eval q.w q.s r z (reg 10) j := .regEq rj (q.addr hj)
  have pe : m 5 j = e.cost := congrArg Entry.cost he
  have pl : m 6 j = e.lc := congrArg Entry.lc he
  have ph : m 7 j = e.hc := congrArg Entry.hc he
  have pu : m 8 j = e.lw := congrArg Entry.lw he
  have pv : m 9 j = e.hw := congrArg Entry.hw he
  apply runStores hi ri
  · exact ((pj _).load hj pe fit.costWord).add ((pj _).load hj pl fit.lcWord) next.costWord
  · exact (pj _).load hj (by simp +decide [pl, Entry.pushHigh]) fit.lcWord
  · exact ((pj _).load hj (by simp +decide [ph]) fit.hcWord).add (.one (q := q)) next.hcWord
  · exact (pj _).load hj (by simp +decide [pu, Entry.pushHigh]) fit.lwWord
  · have wx := q.small (Nat.le_trans (Nat.le_of_lt hx) q.rn)
    have wa := q.small (Nat.le_trans (Nat.le_of_lt ha) q.rn)
    apply ((Eval.regEq rx wx).sub (.regEq ra wa)).add _ next.hwWord
    exact (Eval.regEq hr (q.small q.rn)).mul
      ((pj _).load hj (by simp +decide [pv]) fit.hwWord)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) next.hwWord)
  · decide

end Inv.RAM
