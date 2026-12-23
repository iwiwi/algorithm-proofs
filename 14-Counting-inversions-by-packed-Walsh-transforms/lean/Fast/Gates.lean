module

public import Fast.Vector

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def copyIn : Code :=
  .store 7 0 0 ▷ .repeat 40 (.reg 12) (.store 7 (1+curr) arg)

def gateAddr : E := E.reg 12 + 1 + curr
def gateValue : E :=
  read 10 (slotE 2 curr) (slotE 3 curr) (.read 7 (slotE 0 curr)) (.read 7 (slotE 1 curr))
def gates : Code := .repeat 40 (.reg 10) (.store 7 gateAddr gateValue)
def copyOut : Code := .repeat 40 (.reg 12) (.store 5 curr (.read 7 (slotE 4 curr)))
def circuit : Code := copyIn ▷ gates ▷ copyOut

structure Wires (q : Modulus) (x : Array q.toSlice) (u : Heap) (k : ℕ) : Prop where
  ok : q.networkOK x (u 7) k
  small : ∀ i, i < q.slots k → u 7 i < q.U

variable {q : Modulus} {a : Inv.Scale} {r : Tape} {m : Heap} {x : Array q.toSlice}

theorem run_copyIn (h : Fits a q) (cfg : CircuitRegs q r)
    (hm : stored (q:=q) m x) (hx : words (q:=q) x) :
    ∃ u, Run a.w a.s copyIn r m u (20*q.s) ∧ Only 7 m u ∧ Wires q x u 0 := by
  let m₀ := wr m 7 0 0
  have h0 : Run a.w a.s (.store 7 0 0) r m m₀ 3 :=
    .store .zero h.room.space .zero
  obtain ⟨u,hu,hv⟩ := write_vector (b:=7) (r0:=40) (d:=1) (a:=1+curr) (f:=arg) x
    (h.rows (m:=m₀) cfg) (fun i v hv _ => by
      have hi := i.isLt.trans q.s_lt
      have e : Eval a.w a.s (put r 40 i.val) v curr i.val :=
        .regEq put_eq (h.small hi.le)
      have he : 1+i.val ≤ q.U := by omega
      exact ⟨Eval.one.add e (h.small he),Fits.place (he.trans h.up),h.smallRead e hi
        (by rw [hv 5 (by decide)]; simp +decide [m₀,hm i]) (hx i)⟩)
    (c:=15*q.s) (by change 1+2+2*q.s+q.s*(3+2+1) ≤ _; have := q.sp; omega)
  have hz : u 7 0 = 0 := by rw [hv.kept _ (by omega)]; simp [m₀]
  have hh (i : Fin q.s) : u 7 (i.val+1) = x i := by rw [add_comm]; exact hv.atIndex _
  refine ⟨u,(h0.seq hu).more (by have := q.sp; omega),(Only.wrote _ _ _ _).thenOf hv.only,
    ⟨hz,hh,fun i => Fin.elim0 i⟩,?_⟩
  intro i hi
  by_cases e : i = 0
  · rw [e,hz]; exact q.Upos
  unfold Slice.slots at hi
  let j : Fin q.s := ⟨i-1,by omega⟩
  rw [show i=j.val+1 by dsimp [j]; omega,hh]
  exact hx j

def newGate (q : Modulus) (m : Heap) (i : ℕ) :=
  q.combine (q.atSlot q.program 2 i) (q.atSlot q.program 3 i)
    (m 7 (q.atSlot q.program 0 i)) (m 7 (q.atSlot q.program 1 i))

theorem newGate_lt (q : Modulus) (m : Heap) (i : ℕ) : newGate q m i < q.U :=
  (q.combine_lt _ _ _ _).trans (q.cap_lt (by omega))

theorem Wires.next {k : ℕ} (hk : k < q.gates) (v : Wires q x m k) :
    Wires q x (wr m 7 (q.slots k) (newGate q m k)) (k+1) := by
  let u := wr m 7 (q.slots k) (newGate q m k)
  have same (j : ℕ) (h : j < q.slots k) : u 7 j = m 7 j := by
    simp [u,h.ne]
  have last : u 7 (q.slots k) = newGate q m k := by simp [u]
  refine ⟨⟨(same 0 (by unfold Slice.slots; omega)).trans v.ok.1,?_,?_⟩,?_⟩
  · intro i
    exact (same _ (by unfold Slice.slots; omega)).trans (v.ok.2.1 i)
  · intro i
    change u 7 _ = q.combine _ _ (u 7 _) (u 7 _)
    obtain ⟨h1,h2⟩ := q.accepted.1.1 ⟨i.val,by omega⟩
    have hi : q.s+1+i.val ≤ q.slots k := Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) _
    rw [same _ (h1.trans_le hi),same _ (h2.trans_le hi)]
    by_cases e : i.val = k
    · rw [e]; exact last
    rw [same _ (by unfold Slice.slots; omega)]
    exact v.ok.2.2 ⟨i.val,by omega⟩
  · intro i hi
    change u 7 i < _
    have hl : q.slots (k+1) = q.slots k+1 := by unfold Slice.slots; omega
    by_cases e : i = q.slots k
    · rw [e,last]; exact newGate_lt _ _ _
    rw [same _ (by omega)]
    exact v.small _ (by omega)

theorem gate_eval (h : Fits a q) (cfg : CircuitRegs q r) (t : StockCore q m)
    {i : ℕ} (hr : r 40 = i) (hi : i < q.gates) (v : Wires q x m i) :
    Eval a.w a.s r m gateAddr (q.slots i) ∧ q.slots i < a.s ∧
    Eval a.w a.s r m gateValue (newGate q m i) := by
  have hlen : q.slots i < q.U :=
    (Nat.add_le_add_left hi.le (q.s+1)).trans_lt q.slotsU
  have he : Eval a.w a.s r m curr i :=
    .regEq hr (h.small (hi.trans q.g_small).le)
  have hs : q.s+1 ≤ q.U := q.s_lt
  have hx := (hi.trans_le q.gates_le).trans q.g_size
  have e (j : ℕ) (hj : j < 5) := h.fieldRead cfg hj he hx
  obtain ⟨h0,h1⟩ := q.accepted.1.1 ⟨i,hi⟩
  have a0 := v.small _ h0
  have a1 := v.small _ h1
  have u := h.smallRead (b:=7) (e 0 (by decide)) (h0.trans hlen) rfl a0
  have w := h.smallRead (b:=7) (e 1 (by decide)) (h1.trans hlen) rfl a1
  refine ⟨((h.rows cfg).add Eval.one (h.small hs)).add he (h.small hlen.le),
    Fits.place (hlen.le.trans h.up),?_⟩
  exact Recipe.eval4 linear t.linear h cfg.toFixed (e 2 (by decide)) (e 3 (by decide))
    u w ((q.slot_lt _ _ _).trans q.base_lt) ((q.slot_lt _ _ _).trans q.base_lt)
    a0 a1 ⟨q.slot_lt _ _ _,q.slot_lt _ _ _⟩

theorem run_gates (h : Fits a q) (cfg : CircuitRegs q r) (t : StockCore q m)
    (v : Wires q x m 0) :
    ∃ u, Run a.w a.s gates r m u (3+200*q.gates) ∧ Only 7 m u ∧ Wires q x u q.gates := by
  apply Run.loopState (fun k u => Only 7 m u ∧ Wires q x u k) 190
    (h.gateCount cfg) ⟨Only.same _ _,v⟩
  · intro i hi u hu
    obtain ⟨ha,hb,he⟩ := gate_eval h (cfg.extend 40 i (by decide))
      (hu.1.keep (by decide) t) put_eq hi hu.2
    exact ⟨_,(Run.store (b:=7) ha hb he).more (by decide),
      hu.1.thenOf (Only.wrote _ _ _ _),hu.2.next hi⟩
  · change 1+_+_+_ ≤ _; omega

end Fast.Tab
