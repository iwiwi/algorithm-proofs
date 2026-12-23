module

public import Fast.Scan

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def addInside : Code :=
  .store 1 0 (answer+lookup2 21 (.reg 6) (.reg 41))

def redistribute : Code :=
  reorder ▷ finish ▷ addInside ▷ scanCode

def process : Code :=
  collect ▷ .bind 41 (.read 8 0) redistribute

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i j b acc : ℕ} {xs ys : List ℕ}

theorem addInside_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (g : Job a q base c k b xs ys) (args : ScanArgs q base c k b xs ys r)
    (ha : m 1 0 + count (classify b ys) ≤ a.N*a.N) :
    Run a.w a.s addInside r m (wr m 1 0 (m 1 0+count (classify b ys))) 30 := by
  have et : Eval a.w a.s r m (.reg 41) (enc q.h (classify b ys)) :=
    .regEq args.tags (h.small g.tag.le)
  have ec : Eval a.w a.s r m (lookup2 21 (.reg 6) (.reg 41)) (count (classify b ys)) := by
    apply Eval.change (Recipe.eval2 localCount t.localCount h f.toFixed (f.eh h) et
      (q.hs.trans q.s_lt) g.tag (show q.h ≤ 3*q.h by omega))
    have e := inside_enc g.value
    simpa only [classify,List.length_map,g.length] using e
  have ea : Eval a.w a.s r m answer (m 1 0) :=
    .load .zero h.room.space rfl (answerSmall (by omega))
  exact (Run.store .zero h.room.space (ea.add ec (answerSmall ha))).more (by decide)

theorem redistribute_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (g : Job a q base c k b xs ys) (args : ScanArgs q base c k b xs ys r)
    (rb : r 25=b) (hm : stored (q:=q) m (q.rows ys)) (hy : Digits q.R ys)
    (hc : Children q m base c k b xs)
    (old : m 1 0=acc+count (classify b xs))
    (ha : acc+count (classify b (xs++ys)) ≤ a.N*a.N) :
    ∃ v, Run a.w a.s redistribute r m v (2300*q.s+800*q.gates) ∧ Safe q m v base c k ∧
      Children q v base c k b (xs++ys) ∧ v 1 0=acc+count (classify b (xs++ys)) := by
  obtain ⟨u,hu,eu,su⟩ := reorder_run h f.toCircuitRegs t hm hy g.length g.value
    rb g.radix g.digit args.tags
  have tu := Safe.ofWork base c k t eu
  obtain ⟨v,hv,ev,bv⟩ := finish_run h f su g.validOut ((prior_eq g.value).trans g.length)
  have tv := tu.trans (Safe.ofOnly _ _ _ tu.ready ev (by decide) (by decide) (by decide) (by decide))
  have hv1 : v 1 0 = acc+count (classify b xs) := by
    rw [ev 1 (by decide),eu 1 (by decide) (by decide),old]
  have e := combine_count xs g.valid
  rw [e] at ha
  have hc1 := addInside_run h f tv.ready g args (by omega)
  let w := wr v 1 0 (v 1 0+count (classify b ys))
  have ew : Only 1 v w := Only.wrote _ _ _ _
  have tw := tv.trans (Safe.ofOnly _ _ _ tv.ready ew (by decide) (by decide) (by decide) (by decide))
  have hw1 : w 1 0 = v 1 0+count (classify b ys) := by simp [w]
  have hwc : Children q w base c k b xs := hc.keep
    (by rw [ew 2 (by decide),ev 2 (by decide),eu 2 (by decide) (by decide)])
    (by rw [ew 3 (by decide),ev 3 (by decide),eu 3 (by decide) (by decide)])
  obtain ⟨z,hz,ez,cz,az⟩ := scan_run h f tw.ready g args
    (bv.keep (ew 5 (by decide))) hwc (by omega)
  exact ⟨z,(hu.seq (hv.seq (hc1.seq hz))).more (by have := q.sp; omega),
    tw.trans ez,cz,by omega⟩

theorem process_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (g : Job a q base c k b xs ys)
    (rp : r 28=base) (rc : r 31=c) (rk : r 26=k) (rn : r 39=xs.length)
    (rb : r 25=b) (hm : stored (q:=q) m (q.rows ys)) (hy : Digits q.R ys)
    (hc : Children q m base c k b xs)
    (old : m 1 0=acc+count (classify b xs))
    (ha : acc+count (classify b (xs++ys)) ≤ a.N*a.N) :
    ∃ v, Run a.w a.s process r m v (2400*q.s+800*q.gates) ∧ Safe q m v base c k ∧
      Children q v base c k b (xs++ys) ∧ v 1 0=acc+count (classify b (xs++ys)) := by
  obtain ⟨u,hu,eu,su⟩ := collect_run h f t hm hy g.length g.value rb g.radix g.digit
  let z := enc q.h (classify b ys)
  have ez : Eval a.w a.s r u (.read 8 0) z := h.smallRead .zero q.Upos su g.tag
  have args : ScanArgs q base c k b xs ys (put r 41 z) := by
    constructor <;> simp +decide [rp,rc,rk,rn,z]
  have su' := Safe.ofOnly base c k t eu (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,hv,ev,cv,av⟩ := redistribute_run h (f.extend 41 z (by decide)) su'.ready g args
    (by simp +decide [rb]) (by unfold stored; rw [eu 5 (by decide)]; exact hm) hy
    (hc.keep (eu 2 (by decide)) (eu 3 (by decide))) (by rw [eu 1 (by decide),old]) ha
  exact ⟨v,(hu.seq (.bind ez hv)).more (by simp [E.cost]; have := q.sp; omega),
    su'.trans ev,cv,av⟩

end Fast.Tab
