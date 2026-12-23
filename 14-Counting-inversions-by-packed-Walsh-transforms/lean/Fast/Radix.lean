module

public import Fast.Stable

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Sixteen stable radix passes sort the indices by the input keys. -/
def digitRadix (a : Inv.Scale) := 2^(a.K+1)
def modulusAt (a : Inv.Scale) (j : ℕ) := 2^(j*(a.K+1))

def cursor : E := .reg 6
def oldPos : E := .read 2 cursor
def curDigit : E := (.read 0 oldPos / E.reg 4) % E.reg 2
def clearFreq : Code := .repeat 6 (.reg 2) (.store 4 cursor 0)
def incrFreq : Code :=
  .bind 5 curDigit (.store 4 (.reg 5) (.read 4 (.reg 5) + 1))
def countFreq := Code.repeat 6 (.reg 0) incrFreq
def addFreq : Code :=
  .store 5 (cursor+1) (.read 5 cursor + E.read 4 cursor)
def prefixFreq := Code.store 5 0 0 ▷ .repeat 6 (.reg 2) addFreq
def scatterBody : Code :=
  .bind 5 curDigit <|
  .bind 7 (.read 5 (.reg 5)) <|
  .store 3 (.reg 7) oldPos ▷ .store 5 (.reg 5) (E.reg 7 + 1)
def scatterCode := Code.repeat 6 (.reg 0) scatterBody
def newOrder := Code.repeat 6 (.reg 0) (.store 2 cursor (.read 3 cursor))
def radixPass := clearFreq ▷ countFreq ▷ prefixFreq ▷ scatterCode ▷ newOrder
def startOrder := Code.repeat 6 (.reg 0) (.store 2 cursor cursor)
def putRanks := Code.repeat 6 (.reg 0) (.store 0 oldPos cursor)
def runRadix : Code :=
  .repeat 3 16 (.bind 4 (pow2 (E.reg 3 * (E.reg 1 + 1))) radixPass)
def ranking : Code :=
  findK ▷ .bind 1 scratch (.bind 2 (pow2 (E.reg 1 + 1)) (startOrder ▷ runRadix ▷ putRanks))

structure Keys (a : Inv.Scale) (n : ℕ) (x : Tape) : Prop where
  bound : n ≤ a.N
  small : ∀ i, i < n → x i < 2^a.w

structure HasOrder (m : Heap) (x f : Tape) : Prop where
  keys : m 0=x
  order : m 2=f

structure RadixArgs (a : Inv.Scale) (n u : ℕ) (r : Tape) : Prop where
  len : r 0=n
  radix : r 2=digitRadix a
  divisor : r 4=u
  pos : 0 < u
  fit : u < 2^a.w

variable {a : Inv.Scale} {n u i k : ℕ} {r x f : Tape} {m v : Heap}

theorem rad_eq (a : Inv.Scale) : digitRadix a = 2*a.N := by
  rw [digitRadix,pow_succ,mul_comm]; rfl

theorem rad_pos (a : Inv.Scale) : 0 < digitRadix a := Nat.pow_pos (by decide)

theorem rad_cell (h : i ≤ digitRadix a) : i < a.s := by
  rw [rad_eq] at h
  have := a.npos
  unfold Inv.Scale.s
  omega

theorem key_cell (h : i ≤ a.N) : i < a.s := by
  unfold Inv.Scale.s
  have := a.npos
  omega

theorem RadixArgs.ev (ha : RadixArgs a n u r) (m : Heap) :
    Eval a.w a.s r m (.reg 2) (digitRadix a) :=
  .regEq ha.radix (a.addr (rad_cell le_rfl))

theorem Keys.ev (hk : Keys a n x) (hr : r 0=n) (m : Heap) : Eval a.w a.s r m (.reg 0) n :=
  .regEq hr (a.small hk.bound)

theorem HasOrder.only (h : HasOrder m x f) {b : Bank}
    (ho : Only b m v) (h0 : (0:Bank) ≠ b) (h2 : (2:Bank) ≠ b) :
    HasOrder v x f := ⟨(ho _ h0).trans h.keys,(ho _ h2).trans h.order⟩

theorem evalDigit (ha : RadixArgs a n u r) (hk : Keys a n x) (h : HasOrder m x f)
    (hf : Listing n f) (hi : i < n) :
    Eval a.w a.s (put r 6 i) m curDigit (radixDigit x f u (digitRadix a) i) := by
  have ho := (hf.range i hi).le.trans hk.bound
  have e : Eval a.w a.s (put r 6 i) m cursor i := .regEq put_eq (a.small (hi.le.trans hk.bound))
  have e1 := e.load (b:=2) (key_cell (hi.le.trans hk.bound))
    (congrFun h.order _) (a.small ho)
  have e2 := e1.load (b:=0) (key_cell ho) (congrFun h.keys _) (hk.small _ (hf.range i hi))
  have e3 := e2.div (.regEq (by simp +decide [ha.divisor] : put r 6 i 4=u) ha.fit) ha.pos
  exact e3.rem (.regEq (by simp +decide [ha.radix]) (a.addr (rad_cell le_rfl))) (rad_pos _)

theorem clearFreq_run (ha : RadixArgs a n u r) (h : HasOrder m x f) :
    ∃ v, Run a.w a.s clearFreq r m v (20*a.N) ∧ HasOrder v x f ∧
      ∀ j, j < digitRadix a → v 4 j=0 := by
  obtain ⟨v,hv,hw⟩ := write_vector (r0:=6) (b:=4) (d:=0) (a:=cursor) (f:=0)
    (fun _ : Fin (digitRadix a) => 0) (ha.ev m) (fun i _ _ _ => by
      simp only [zero_add]
      exact ⟨.regEq put_eq (a.addr (rad_cell i.isLt.le)),rad_cell i.isLt.le,.zero⟩)
    (c:=20*a.N) (by
      change 1+2+2*digitRadix a+digitRadix a*3 ≤ _
      rw [rad_eq]; have := a.npos; omega)
  exact ⟨v,hv,h.only hw.only (by decide) (by decide),fun j hj => by simpa using hw.atIndex ⟨j,hj⟩⟩


def FreqOK (a : Inv.Scale) (x f : Tape) (u i : ℕ) (v : Heap) :=
  HasOrder v x f ∧ ∀ j, j < digitRadix a → v 4 j=equalCount i (radixDigit x f u (digitRadix a)) j

theorem countFreq_run (ha : RadixArgs a n u r) (hk : Keys a n x)
    (hf : Listing n f) (h : HasOrder m x f) (hz : ∀ j, j < digitRadix a → m 4 j=0) :
    ∃ v, Run a.w a.s countFreq r m v (30*a.N) ∧ FreqOK a x f u n v := by
  let d := radixDigit x f u (digitRadix a)
  refine Run.loopState (FreqOK a x f u) 20 (hk.ev ha.len m)
    ⟨h,fun j hj => by rw [hz _ hj,equal_zero]⟩ ?_ ?_
  · intro i hi v hv
    have he := evalDigit ha hk hv.1 hf hi
    have dl : d i < digitRadix a := Nat.mod_lt _ (rad_pos a)
    let r1 := put (put r 6 i) 5 (d i)
    have ed : Eval a.w a.s r1 v (.reg 5) (d i) := .regEq put_eq he.word
    have eq := equal_bound i d (d i)
    have en := hi.le.trans hk.bound
    have e1 := ed.load (b:=4) (rad_cell dl.le) (hv.2 _ dl) (a.small (eq.trans en))
    have en' : equalCount i d (d i)+1 ≤ a.N := by have := hk.bound; omega
    have e2 := e1.add Eval.one (a.small en')
    refine ⟨_,(Run.bind he (Run.store (b:=4) ed (rad_cell dl.le) e2)).more (by decide),
      hv.1.only (Only.wrote _ _ _ _) (by decide) (by decide),?_⟩
    intro j hj
    change _ = equalCount (i+1) d j
    rw [equal_succ,wr_self]
    by_cases e : d i = j
    · subst j
      rw [put_eq,ite_eq_left rfl]
    rw [put_ne (Ne.symm e),ite_eq_right e,add_zero]
    exact hv.2 _ hj
  · have := hk.bound
    have := a.npos
    change 1+2+2*n+n*20 ≤ _
    omega

def OffsetsOK (a : Inv.Scale) (n : ℕ) (x f : Tape) (u i : ℕ) (v : Heap) :=
  FreqOK a x f u n v ∧ ∀ j, j ≤ i → v 5 j=earlier n (radixDigit x f u (digitRadix a)) j

theorem prefixFreq_run (ha : RadixArgs a n u r) (hk : Keys a n x) (h : FreqOK a x f u n m) :
    ∃ v, Run a.w a.s prefixFreq r m v (50*a.N) ∧ OffsetsOK a n x f u (digitRadix a) v := by
  let d := radixDigit x f u (digitRadix a)
  have hz : Run a.w a.s (.store 5 0 0) r m (wr m 5 0 0) 3 :=
    .store .zero (key_cell (Nat.zero_le _)) .zero
  have h0 : OffsetsOK a n x f u 0 (wr m 5 0 0) :=
    ⟨⟨h.1.only (Only.wrote _ _ _ _) (by decide) (by decide),by rw [wr_other (by decide : (4:Bank) ≠ 5)]; exact h.2⟩,by
      intro j hj
      have : j=0 := by omega
      simp [this,earlier_zero]⟩
  suffices ∃ v, Run a.w a.s (.repeat 6 (.reg 2) addFreq) r (wr m 5 0 0) v (40*a.N) ∧
      OffsetsOK a n x f u (digitRadix a) v by
    obtain ⟨v,hv,hw⟩ := this
    exact ⟨v,(hz.seq hv).more (by have := a.npos; omega),hw⟩
  refine Run.loopState (OffsetsOK a n x f u) 14 (ha.ev _) h0 ?_ ?_
  · intro i hi v hv
    have hc := rad_cell hi.le
    have e : Eval a.w a.s (put r 6 i) v cursor i := .regEq put_eq (a.addr hc)
    have ep := e.load (b:=5) hc (hv.2 i le_rfl)
      (a.small ((earlier_bound n d i).trans hk.bound))
    have ef := e.load (b:=4) hc (hv.1.2 i hi)
      (a.small ((equal_bound n d i).trans hk.bound))
    have e' := ep.add ef (a.small (by rw [← earlier_succ]; exact (earlier_bound n d _).trans hk.bound))
    have hd := rad_cell hi
    have rt : Run a.w a.s addFreq (put r 6 i) v (wr v 5 (i+1) (earlier n d (i+1))) 14 :=
      (Run.store (e.add .one (a.addr hd)) hd (e'.change (earlier_succ _ _ _).symm)).more
        (by decide)
    refine ⟨_,rt,⟨hv.1.1.only (Only.wrote _ _ _ _) (by decide) (by decide),?_⟩,?_⟩
    · rw [wr_other (by decide : (4:Bank) ≠ 5)]
      exact hv.1.2
    intro j hj
    by_cases hji : j=i+1
    · subst j; rw [wr_self,put_eq]
    rw [wr_self,put_ne hji]
    exact hv.2 _ (by omega)
  · change 1+2+2*digitRadix a + digitRadix a*14 ≤ _
    rw [rad_eq]
    have := a.npos
    omega
end Fast.Tab
