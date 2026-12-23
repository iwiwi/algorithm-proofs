module

public import Fast.WideStart

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

def idx : E := .reg 8
def here := radixE + idx
def there := radixE + (idx+1)
def oldLen := E.read 28 here
def oldGuess := E.read 29 here
def nextLen := oldLen + (1 - less (idx+1) (pow2 oldLen))
def nextGuess := oldGuess - less (radixE*radixE) ((here+1)*oldGuess)
def advance := Code.store 28 there nextLen ▷ .store 29 there nextGuess
def setupTables := Code.store 28 radixE 0 ▷ .store 29 radixE radixE ▷ .repeat 8 radixE advance
def prepare := findK ▷ setupTables

structure Partial (a : Inv.Scale) (m : Heap) (i : ℕ) (v : Heap) : Prop where
  data : Agrees a m v
  key : v 10 0=a.K
  lengths : ∀ j, j ≤ i → v 28 (B a+j)=lengthOf j
  guesses : ∀ j, j ≤ i → v 29 (B a+j)=guess a j

variable {a : Inv.Scale} {n i k x : ℕ} {m v : Heap} {b : Bank} {r : Tape}

theorem Agrees.table (h : Agrees a m v) (hb : b ≠ 10) (hi : B a ≤ i) :
    Agrees a m (wr v b i x) := by
  intro c j hj
  by_cases e : c=b
  · subst c
    rw [B_eq] at hi
    rw [wr_self,put_ne (by simp [reserve,hb]; omega)]
    exact h _ _ hj
  rw [wr_other e]; exact h _ _ hj

theorem initTables (h : Agrees a m v) (hk : v 10 0=a.K) :
    Partial a m 0 (wr (wr v 28 (B a) 0) 29 (B a) (B a)) := by
  refine ⟨(h.table (b:=28) (by decide) le_rfl).table (by decide) le_rfl,?_,?_,?_⟩
  · simp +decide [hk]
  · intro j hj
    simp +decide [show j=0 by omega,len_zero]
  intro j hj
  simp +decide [show j=0 by omega,guess_first]

theorem Partial.next (h : Partial a m i v) :
    Partial a m (i+1) (wr (wr v 28 (B a+(i+1)) (lengthOf (i+1))) 29
      (B a+(i+1)) (guess a (i+1))) := by
  have e := Nat.le_add_right (B a) (i+1)
  refine ⟨(h.data.table (b:=28) (by decide) e).table (by decide) e,?_,?_,?_⟩
  · simp +decide [h.key]
  · intro j hj
    rw [wr_other (by decide : (28:Bank) ≠ 29),wr_self]
    by_cases hh : j=i+1
    · subst j; rw [put_eq]
    rw [put_ne (by omega)]
    exact h.lengths _ (by omega)
  intro j hj
  rw [wr_self]
  by_cases hh : j=i+1
  · subst j; rw [put_eq]
  rw [put_ne (by omega),wr_other (by decide : (29:Bank) ≠ 28)]
  exact h.guesses _ (by omega)

theorem bf (a : Inv.Scale) : B a ≤ F a := by have := BF a; omega

theorem advance_run (r : Tape) (h : Partial a m i v) (hi : i < B a) :
    ∃ z, Run (wide a) (cells a) advance (put r 8 i) v z 200 ∧ Partial a m (i+1) z := by
  let t := put r 8 i
  have ei : Check a t v idx i := .regEq put_eq (small (hi.le.trans (bf a)))
  have ei' := ei.add one (small (hi.trans_le (bf a)))
  have ek := radix_eval (r:=t) h.key
  have at0 := ek.add ei (tableAddress hi.le)
  have at1 := ek.add ei' (tableAddress hi)
  have hl : lengthOf i ≤ bits a := len_le hi
  have hlw : lengthOf i < wide a :=
    (hl.trans_lt (show bits a < a.w from kw _)).trans_le (wwide a)
  have el := at0.load (b:=28) (tableCell hi.le) (h.lengths _ le_rfl)
    (hlw.trans Nat.lt_two_pow_self)
  have hb := one.sub (ei'.test (el.pow hlw))
  have lt : lengthOf (i+1) ≤ B a+1 :=
    by unfold lengthOf; have := Nat.log2_le_self (i+1); split <;> omega
  have en : Check a t v nextLen (lengthOf (i+1)) := by
    have hw : lengthOf (i+1) < 2^wide a := small (by have := BF a; have := bp a; omega)
    rw [len_step] at hw ⊢
    exact el.add hb hw
  let y := wr v 28 (B a+(i+1)) (lengthOf (i+1))
  have es : Run (wide a) (cells a) (.store 28 there nextLen) t v y
      (there.cost+nextLen.cost+1) := .store at1 (tableCell hi) en
  have ei2 : Check a t y idx i := .regEq put_eq ei.word
  have ek2 := radix_eval (r:=t) (m:=y) (a:=a) (by simp +decide [y,h.key])
  have at2 := ek2.add ei2 (tableAddress hi.le)
  have at3 := ek2.add (ei2.add one ei'.word) (tableAddress hi)
  have eg := at2.load (b:=29) (tableCell hi.le)
    ((congrFun (wr_other (m:=v) (b:=28) (d:=29) (i:=B a+(i+1)) (x:=lengthOf (i+1))
      (by decide)) _).trans (h.guesses _ le_rfl)) (small ((guess_bound _ _).trans (bf a)))
  have hh : B a+i+1 ≤ F a := by have := BF a; omega
  have bb : B a ≤ 2*F a := by have := bf a; omega
  have hg := (at2.add one (small hh)).mul eg
    (product (by omega : B a+i+1 ≤ 2*F a) ((guess_bound _ _).trans bb))
  have eb := ek2.mul ek2 (product bb bb)
  have ec : Check a t y nextGuess (guess a (i+1)) := (eg.sub (eb.test hg)).change
    (guess_step _ _).symm
  exact ⟨_,(es.seq (Run.store at3 (tableCell hi) ec)).more (by decide),h.next⟩


theorem setupTables_run (h : Agrees a m v) (hk : v 10 0=a.K) (r : Tape) :
    ∃ z, Run (wide a) (cells a) setupTables r v z (3400*a.N) ∧ Sim a m z := by
  have ht := initTables h hk
  have ec : B a < cells a := by simpa using tableCell (a:=a) (Nat.zero_le _)
  have el := radix_eval (r:=r) hk
  have h1 := Run.store (b:=28) el ec .zero
  have ek := radix_eval (r:=r) (m:=wr v 28 (B a) 0) (a:=a) (by simp +decide [hk])
  have h2 := Run.store (b:=29) ek ec ek
  obtain ⟨z,hz,hv⟩ := Run.loopState (i:=8) (p:=advance) (r:=r) (Partial a m) 200
    (radix_eval ht.key) ht (fun _ hi _ h => advance_run _ h hi)
    (t:=3300*a.N) (by
      change 6+2+2*B a+B a*200 ≤ _
      rw [B_eq,Inv.Scale.s]
      have := a.npos
      omega)
  refine ⟨z,(h1.seq (h2.seq hz)).more ?_,hv.data,hv.key,hv.lengths,hv.guesses⟩
  change 8+(13+3300*a.N+1)+1 ≤ _
  have := a.npos
  omega

theorem prepare_run {xs : List ℕ} (ha : a=scale xs.length) :
    ∃ v, Run (wide a) (cells a) prepare (init xs.length) (start xs) v (3500*a.N) ∧
      Sim a (start xs) v := by
  obtain ⟨v,hv,iv,kv⟩ := wide_find ha
  obtain ⟨z,hz,sz⟩ := setupTables_run iv kv (init xs.length)
  exact ⟨z,(hv.seq hz).more (by have := a.npos; omega),sz⟩

theorem prepare_plain : prepare.plain := by
  repeat' constructor

def compile (p : Code) := prepare ▷ lower p

theorem compile_plain (p : Code) : (compile p).plain := ⟨prepare_plain,lower_plain p⟩

theorem compile_run {p : Code} {xs : List ℕ} {w : Heap} {t : ℕ}
    (ha : a=scale xs.length) (hr : Run a.w a.s p (init xs.length) (start xs) w t) :
    ∃ v, Run (wide a) (cells a) (compile p) (init xs.length) (start xs) v
       (3500*a.N+(weight p+1)*t+1) ∧ v 1 0=w 1 0 := by
  obtain ⟨u,hu,su⟩ := prepare_run ha
  obtain ⟨v,hv,sv⟩ := simulate hr (Nat.lt_succ_self _) su
  exact ⟨v,hu.seq hv,by simpa +decide [reserve] using sv.data 1 0 (Inv.RAM.Scale.cell0 a)⟩
end Fast.Arith
