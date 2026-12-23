module

public import Fast.Stock

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def cutCode := perWord (lookup2 15 (.reg 25) arg)
def glueCode := perWord (lookup 16 arg)
def midCode := perWord (lookup2 18 (.reg 41) arg)
def reorder := cutCode ▷ transpose ▷ midCode ▷ transpose ▷ glueCode

abbrev classify (b : ℕ) (xs : List ℕ) := xs.map (· / b)

variable {q : Modulus} {a : Inv.Scale} {r : Tape} {m : Heap} {x : Array q.toSlice}
  {b z : ℕ} {xs : List ℕ}

theorem cut_run (h : Fits a q) (cfg : CircuitRegs q r) (t : Loaded q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x)
    (rb : r 25 = b) (hp : 0 < b) (hb : b ≤ q.R) :
    ∃ v, Run a.w a.s cutCode r m v (130*q.s) ∧ Only 5 m v ∧
      stored (q:=q) v (fun i => q.splitRow b (x i)) := by
  apply run_perWord h cfg hm hx _ (by decide)
  intro i u hu _ ex
  have he : Eval a.w a.s (put r 40 i.val) u (.reg 25) b :=
    .regEq (by simp +decide [rb]) (h.small (hb.trans q.R_lt.le))
  exact Recipe.eval2 splitRow (t.one hu (by decide)).cut h
    (cfg.extend 40 i.val (by decide)).toFixed he ex (hb.trans_lt q.R_lt) (hx i) hp

theorem glue_run (h : Fits a q) (cfg : CircuitRegs q r) (t : Loaded q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x) :
    ∃ v, Run a.w a.s glueCode r m v (130*q.s) ∧ Only 5 m v ∧
      stored (q:=q) v (fun i => q.glueRow (x i)) := by
  apply run_perWord h cfg hm hx _ (by decide)
  intro i u hu _ ex
  exact Recipe.eval glueRow (t.one hu (by decide)).glue h
    (cfg.extend 40 i.val (by decide)).toFixed ex (hx i) trivial

theorem mid_run (h : Fits a q) (cfg : CircuitRegs q r) (t : Loaded q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x)
    (rz : r 41 = z) (hz : z < q.U) :
    ∃ v, Run a.w a.s midCode r m v (130*q.s) ∧ Only 5 m v ∧
      stored (q:=q) v (fun i => permute q.h q.a z (x i) q.M q.s) := by
  apply run_perWord h cfg hm hx _ (by decide)
  intro i u hu _ ex
  have he : Eval a.w a.s (put r 40 i.val) u (.reg 41) z :=
    .regEq (by simp +decide [rz]) (h.small hz.le)
  exact Recipe.eval2 middle (t.one hu (by decide)).mid h
    (cfg.extend 40 i.val (by decide)).toFixed he ex hz (hx i) trivial

theorem Slice.tagSize {q : Slice} (e : xs.length = q.M) (hf : Digits q.s (classify b xs)) :
    enc q.h (classify b xs) < q.U := by
  have h := enc_le hf
  rw [classify,List.length_map,e] at h
  exact h.trans (q.cap_lt (by have := q.Mtags; omega))

theorem reorder_run (h : Fits a q) (cfg : CircuitRegs q r) (t : Loaded q m)
    (hm : stored (q:=q) m (q.rows xs)) (hx : Digits q.R xs) (e : xs.length = q.M)
    (hf : Digits q.s (classify b xs))
    (rb : r 25 = b) (hp : 0 < b) (hb : b ≤ q.R)
    (rz : r 41 = enc q.h (classify b xs)) :
    ∃ v, Run a.w a.s reorder r m v (1600*q.s+800*q.gates) ∧ Work m v ∧
      stored (q:=q) v (q.rows (route (· / b) (· % b) xs q.s)) := by
  obtain ⟨u,hu,eu,su⟩ := cut_run h cfg t hm
    (fun i => (q.rows_lt _ i).trans q.Wcap) rb hp hb
  have tu := t.work eu.work5
  obtain ⟨v,y,hv,ev,sv,wv,yt⟩ := transpose_run h cfg tu.toStockCore su
    (fun i => (q.split_lt _ _).trans q.Wcap)
  have tv := tu.work ev
  obtain ⟨w,hw,ew,sw⟩ := mid_run h cfg tv sv (fun i => (wv i).trans q.Wcap)
    rz (Slice.tagSize (q:=q.toSlice) e hf)
  rw [Modulus.split_correct hx e wv yt,Modulus.middle_correct (q:=q) e hf] at sw
  have tw := tv.work ew.work5
  have hl : (route (· / b) (· % b) xs q.s).length=q.M := (route_length hf).trans e
  obtain ⟨l,d,hl',el,sl,wl,dt⟩ := transpose_run h cfg tw.toStockCore sw
    (fun i => (q.slabs_lt hl i).trans q.Wcap)
  obtain ⟨j,hj,ej,sj⟩ := glue_run h cfg (tw.work el) sl (fun i => (wl i).trans q.Wcap)
  rw [Modulus.glue_correct (q:=q) (route_digits (fun _ => (Nat.mod_lt _ hp).trans_le hb) _ _ _) hl dt] at sj
  exact ⟨j,(hu.seq (hv.seq (hw.seq (hl'.seq hj)))).more (by have := q.sp; omega),
    eu.work5.link (ev.link (ew.work5.link (el.link ej.work5))),sj⟩

end Fast.Tab
