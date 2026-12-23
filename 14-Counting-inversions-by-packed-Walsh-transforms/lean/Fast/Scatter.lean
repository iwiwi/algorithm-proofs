module

public import Fast.Radix

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

variable {a : Inv.Scale} {n u i : ℕ} {r x f d : Tape} {m v : Heap}

/-- Counts in bank five start at the offset of each digit. Bank three
records the old index at each destination visited so far. -/
structure Scattered (a : Inv.Scale) (n : ℕ) (x f d : Tape) (i : ℕ) (v : Heap) : Prop where
  has : HasOrder v x f
  next : ∀ j, j < digitRadix a → v 5 j=earlier n d j + equalCount i d j
  wrote : ∀ j, j < i → v 3 (writePos n d j)=f j

theorem scatterCode_run (ha : RadixArgs a n u r) (hk : Keys a n x)
    (hf : Listing n f) (h : OffsetsOK a n x f u (digitRadix a) m)
    (e : d = radixDigit x f u (digitRadix a)) :
    ∃ v, Run a.w a.s scatterCode r m v (40*a.N) ∧ Scattered a n x f d n v := by
  subst d
  let d := radixDigit x f u (digitRadix a)
  refine Run.loopState (Scattered a n x f d) 30 (hk.ev ha.len m)
    ⟨h.1.1,fun j hj => by rw [equal_zero,add_zero]; exact h.2 _ hj.le,by simp⟩ ?_ ?_
  · intro i hi v hv
    have he := evalDigit ha hk hv.has hf hi
    have dl : d i < digitRadix a := Nat.mod_lt _ (rad_pos a)
    let r1 := put (put r 6 i) 5 (d i)
    have ed : Eval a.w a.s r1 v (.reg 5) (d i) := .regEq put_eq he.word
    have hl := writePos_lt d hi
    have hn : writePos n d i+1 ≤ a.N := hl.trans_le hk.bound
    have ep : Eval a.w a.s r1 v (.read 5 (.reg 5)) (writePos n d i) :=
      ed.load (rad_cell dl.le) (hv.next _ dl) (a.small (by omega))
    let r2 := put r1 7 (writePos n d i)
    let z := wr v 3 (writePos n d i) (f i)
    have o : Eval a.w a.s r2 v cursor i := .regEq (by simp +decide [r2,r1])
      (a.small (hi.le.trans hk.bound))
    have oi := o.load (b:=2) (key_cell (hi.le.trans hk.bound))
      (congrFun hv.has.order _) (a.small ((hf.range i hi).le.trans hk.bound))
    have first : Run a.w a.s (.store 3 (.reg 7) oldPos) r2 v z 4 :=
      .store (.regEq put_eq ep.word) (key_cell (by omega)) oi
    have ep' : Eval a.w a.s r2 z (.reg 7) (writePos n d i) := .regEq put_eq ep.word
    have ed' : Eval a.w a.s r2 z (.reg 5) (d i) :=
      .regEq (by simp +decide [r2,r1]) he.word
    have last := Run.store (b:=5) ed' (rad_cell dl.le) (ep'.add .one (a.small hn))
    refine ⟨_,(Run.bind he (.bind ep (first.seq last))).more (by decide),
      ⟨(hv.has.only (Only.wrote v 3 _ _) (by decide) (by decide)).only
        (Only.wrote _ 5 _ _) (by decide) (by decide),?_,?_⟩⟩
    · intro j hj
      rw [wr_self,equal_succ]
      by_cases e : d i=j
      · subst j
        rw [put_eq,ite_eq_left rfl,writePos,add_assoc]
      rw [put_ne (Ne.symm e),ite_eq_right e,add_zero]
      unfold z
      rw [wr_other (by decide : (5:Bank) ≠ 3)]
      exact hv.next _ hj
    intro j hj
    rw [wr_other (by decide : (3:Bank) ≠ 5)]
    unfold z
    rw [wr_self]
    by_cases e : j=i
    · subst j; exact put_eq
    have hne : writePos n d j ≠ writePos n d i :=
      fun t => e ((pos_listing n d).inj j (by omega) i hi t)
    rw [put_ne hne]
    exact hv.wrote j (by omega)
  change 1+2+2*n+n*30 ≤ _
  have := a.npos
  have := hk.bound
  omega

theorem newOrder_run (hr : r 0=n) (hk : Keys a n x) (hf : Listing n f)
    (h : Scattered a n x f d n m) :
    ∃ v, Run a.w a.s newOrder r m v (10*a.N) ∧ v 0=x ∧
      ∀ i, i < n → v 2 (writePos n d i) = f i := by
  have hw := scatter_listing hf (pos_listing n d) h.wrote
  obtain ⟨v,hv,ew⟩ := write_vector (b:=2) (d:=0) (a:=cursor) (r0:=6) (f:=.read 3 cursor)
    (fun i : Fin n => m 3 i.val) (hk.ev hr m) (fun i y hy _ => by
      simp only [zero_add]
      have hi := i.isLt.le.trans hk.bound
      have e : Eval a.w a.s (put r 6 i.val) y cursor i.val := .regEq put_eq (a.small hi)
      exact ⟨e,key_cell hi,e.load (key_cell hi) (congrFun (hy 3 (by decide)) _)
        (a.small ((hw.range _ i.isLt).le.trans hk.bound))⟩)
    (c:=10*a.N) (by
      change 1+2+2*n+n*4 ≤ _
      have := a.npos
      have := hk.bound
      omega)
  refine ⟨v,hv,(ew.only 0 (by decide)).trans h.has.keys,?_⟩
  intro i hi
  have e := ew.atIndex ⟨writePos n d i,writePos_lt d hi⟩
  simp only [zero_add] at e
  exact e.trans (h.wrote _ hi)

theorem radixPass_run (ha : RadixArgs a n u r) (hk : Keys a n x)
    (hf : OrderedAt n f x u) (h : HasOrder m x f) :
    ∃ v, Run a.w a.s radixPass r m v (160*a.N) ∧ v 0=x ∧
      OrderedAt n (v 2) x (u*digitRadix a) := by
  obtain ⟨v,hv,ov,zv⟩ := clearFreq_run ha h
  obtain ⟨w,hw,zw⟩ := countFreq_run ha hk hf.toListing ov zv
  obtain ⟨s,hs,zs⟩ := prefixFreq_run ha hk zw
  obtain ⟨y,hy,zy⟩ := scatterCode_run ha hk hf.toListing zs rfl
  obtain ⟨z,hz,oz,ez⟩ := newOrder_run ha.len hk hf.toListing zy
  refine ⟨z,(hv.seq (hw.seq (hs.seq (hy.seq hz)))).more ?_,oz,stable_pass hf rfl ez⟩
  have := a.npos
  omega

end Fast.Tab
