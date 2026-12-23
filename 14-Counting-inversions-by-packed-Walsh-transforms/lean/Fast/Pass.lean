module

public import Fast.Gates

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Banks 5 and 7 contain the working rows and the gate values. -/
def Work (m v : Heap) := ∀ b, b ≠ 5 → b ≠ 7 → v b = m b

variable {q : Modulus} {a : Inv.Scale} {r : Tape} {m u v : Heap} {x : Array q.toSlice}

theorem Work.keep (h : Work m u) (k : StockCore q m) : StockCore q u :=
  ⟨k.linear.keep (h _ (by decide) (by decide)),k.phase.keep (h _ (by decide) (by decide)),
   k.turn.keep (h _ (by decide) (by decide)),k.spread.keep (h _ (by decide) (by decide)),
   k.shrink.keep (h _ (by decide) (by decide))⟩

theorem Work.link (h : Work m u) (g : Work u v) : Work m v :=
  fun b hb eb => (g b hb eb).trans (h b hb eb)

theorem Only.work5 (h : Only 5 m u) : Work m u := fun b hb _ => h b hb
theorem Only.work7 (h : Only 7 m u) : Work m u := fun b _ eb => h b eb

theorem run_copyOut (h : Fits a q) (cfg : CircuitRegs q r)
    (w : Wires q x m q.gates) :
    ∃ u, Run a.w a.s copyOut r m u (60*q.s) ∧ Only 5 m u ∧
      stored (q:=q) u (q.readout (m 7)) ∧ words (q:=q) (q.readout (m 7)) := by
  have ht (j : Fin q.s) := q.accepted.1.2 j
  have hw : words (q:=q) (q.readout (m 7)) := fun j => w.small _ (ht j)
  obtain ⟨u,hu,hv⟩ := write_vector (b:=5) (r0:=40) (d:=0) (a:=curr)
    (f:=.read 7 (slotE 4 curr)) (q.readout (m 7)) (h.rows cfg)
    (fun i v hv _ => by
      simp only [zero_add]
      have hi := i.isLt.trans q.s_lt
      have e : Eval a.w a.s (put r 40 i.val) v curr i.val :=
        .regEq put_eq (h.small hi.le)
      have he := h.fieldRead (cfg.extend 40 i.val (by decide)) (by decide : 4 < 5) e
        (i.isLt.trans q.s_size)
      exact ⟨e,Fits.place (hi.le.trans h.up),h.smallRead he ((ht i).trans q.slotsU)
        (by rw [hv 7 (by decide)]; rfl) (hw i)⟩)
    (c:=60*q.s) (by
      have hs := q.sp
      have he : curr.cost+(E.read 7 (slotE 4 curr)).cost+1 ≤ 50 := by decide
      have h' := Nat.mul_le_mul_left q.s he
      simp only [E.cost] at h' ⊢
      omega)
  exact ⟨u,hu,hv.only,fun i => by simpa using hv.atIndex i,hw⟩

theorem run_circuit (h : Fits a q) (cfg : CircuitRegs q r) (t : StockCore q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x) (hin : q.inBound x) :
    ∃ u y, Run a.w a.s circuit r m u (100*q.s+200*q.gates) ∧ Work m u ∧
      stored (q:=q) u y ∧ words (q:=q) y ∧ q.computed x y := by
  obtain ⟨v,hv,ev,wv⟩ := run_copyIn h cfg hm hx
  obtain ⟨w,hw,ew,ww⟩ := run_gates h cfg (ev.keep (by decide) t) wv
  obtain ⟨u,hu,eu,sv,wu⟩ := run_copyOut h cfg ww
  exact ⟨u,_,(hv.seq (hw.seq hu)).more (by have := q.sp; omega),
    ev.work7.link (ew.work7.link eu.work5),sv,wu,Modulus.actual ww.ok hin⟩

def beginShift := perWord (lookup 13 (lookup2 12 curr arg))
def signs := perWord (lookup2 11 curr arg)
def endShift := perWord (lookup2 12 curr (lookup 14 arg))

theorem begin_run (h : Fits a q) (cfg : CircuitRegs q r) (t : StockCore q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x) :
    ∃ v, Run a.w a.s beginShift r m v (130*q.s) ∧ Only 5 m v ∧
      stored (q:=q) v (q.spreadAll (q.turnAll x)) := by
  apply run_perWord h cfg hm hx _ (by decide)
  intro i u hu ei ex
  have f := (cfg.extend 40 i.val (by decide)).toFixed
  have st := hu.keep (by decide) t
  have e := Recipe.eval2 turn st.turn h f ei ex (i.isLt.trans q.s_lt) (hx i) i.isLt
  exact Recipe.eval spread st.spread h f e
    ((q.turn_lt i.val (x i)).trans (q.cap_lt (by omega))) trivial

theorem signs_run (h : Fits a q) (cfg : CircuitRegs q r) (t : StockCore q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x) :
    ∃ v, Run a.w a.s signs r m v (130*q.s) ∧ Only 5 m v ∧
      stored (q:=q) v (q.phaseAll x) := by
  apply run_perWord h cfg hm hx _ (by decide)
  intro i u hu ei ex
  exact Recipe.eval2 phase (hu.keep (by decide) t).phase h
    (cfg.extend 40 i.val (by decide)).toFixed ei ex (i.isLt.trans q.s_lt) (hx i) trivial

theorem end_run (h : Fits a q) (cfg : CircuitRegs q r) (t : StockCore q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x) :
    ∃ v, Run a.w a.s endShift r m v (130*q.s) ∧ Only 5 m v ∧
      stored (q:=q) v (q.turnAll (q.shrinkAll x)) := by
  apply run_perWord h cfg hm hx _ (by decide)
  intro i u hu ei ex
  have f := (cfg.extend 40 i.val (by decide)).toFixed
  have st := hu.keep (by decide) t
  have e := Recipe.eval shrink st.shrink h f ex (hx i) trivial
  exact Recipe.eval2 turn st.turn h f ei e (i.isLt.trans q.s_lt)
    ((q.shrink_lt (x i)).trans (q.cap_lt (by omega))) i.isLt

def transpose : Code := beginShift ▷ circuit ▷ signs ▷ circuit ▷ endShift

theorem transpose_run (h : Fits a q) (cfg : CircuitRegs q r) (t : StockCore q m)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x) :
    ∃ v y, Run a.w a.s transpose r m v (600*q.s+400*q.gates) ∧ Work m v ∧
      stored (q:=q) v y ∧ (∀ i, y i < 2^q.W) ∧ q.transposed x y := by
  obtain ⟨b,hb,eb,sb⟩ := begin_run h cfg t hm hx
  have wb : words (q:=q) (q.spreadAll (q.turnAll x)) := fun i =>
    (q.spread_lt _).trans (q.cap_lt (by omega))
  have tb := eb.work5.keep t
  obtain ⟨u,y,hu,eu,su,wu,y1⟩ := run_circuit h cfg tb sb wb (q.spread_bound _)
  have tu := eu.keep tb
  obtain ⟨v,hv,ev,sv⟩ := signs_run h cfg tu su wu
  have wv : words (q:=q) (q.phaseAll y) := fun i =>
    (q.phase_lt _ _).trans (q.cap_lt (by omega))
  have tv := ev.work5.keep tu
  obtain ⟨k,z,hk,ek,sk,wk,y2⟩ := run_circuit h cfg tv sv wv (q.phase_bound _)
  obtain ⟨w,hw,ew,sw⟩ := end_run h cfg (ek.keep tv) sk wk
  exact ⟨w,_,(hb.seq (hu.seq (hv.seq (hk.seq hw)))).more (by have := q.sp; omega),
    eb.work5.link (eu.link (ev.work5.link (ek.link ew.work5))),sw,
    fun _ => q.turn_lt _ _,Modulus.transpose y1 y2⟩

end Fast.Tab
