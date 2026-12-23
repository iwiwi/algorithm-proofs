module

public import Fast.Clear

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def oneBatch : Code := loadCode ▷ .bind 39 (E.reg 29 * E.reg 14) process
def batches : Code := .repeat 29 (sizeE / E.reg 14) oneBatch
def parentCode : Code := saveCode ▷ clear ▷ batches

structure Partial (q : Modulus) (m v : Heap) (base c k b : ℕ) (xs : List ℕ) (j : ℕ) : Prop where
  safe : Safe q m v base c k
  children : Children q v base c k b (xs.take (j*q.M))
  ans : v 1 0 = m 1 0 + count (classify b (xs.take (j*q.M)))

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k j b : ℕ} {xs : List ℕ}

theorem count_part (b i : ℕ) (xs : List ℕ) :
    count (classify b (xs.take i)) ≤ count (classify b xs) := by
  have e := List.take_append_drop i xs
  have h := pairs_append (fun x y : ℕ => decide (y < x))
    (classify b (xs.take i)) (classify b (xs.drop i))
  rw [classify,classify,← List.map_append,e] at h
  unfold count classify
  omega

theorem oneBatch_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (ar : ParentArgs base c k b r) (hc : Saved q m xs)
    (e : Partial q m v base c k b xs j) (hj : j < xs.length/q.M)
    (ha : m 1 0 + count (classify b xs) ≤ a.N*a.N) :
    ∃ u, Run a.w a.s oneBatch (put r 29 j) v u (2500*q.s+800*q.gates) ∧
      Partial q m u base c k b xs (j+1) := by
  have f0 := f.extend 29 j (by decide)
  obtain ⟨w,hw,ew,sw⟩ := load_run h f0 p put_eq hj (hc.keep e.safe.source)
  have tw := Safe.ofOnly base c k e.safe.ready ew (by decide) (by decide) (by decide) (by decide)
  have hl := (Nat.mul_le_mul_right q.M hj.le).trans p.endAt.le
  have hn := hl.trans p.xn
  have ei : Eval a.w a.s (put r 29 j) w (.reg 29) j :=
    .regEq put_eq (a.small ((Nat.le_mul_of_pos_right _ q.Mp).trans hn))
  have ee := ei.mul (f0.em h) (a.small hn)
  have f1 := f0.extend 39 (j*q.M) (by decide)
  have ar1 := (ar.set 29 j (by decide)).set 39 (j*q.M) (by decide)
  have hd : Digits q.R (packet q.M xs j) := (p.bound.drop _).take _
  have hle : m 1 0 + count (classify b (xs.take (j*q.M) ++ packet q.M xs j)) ≤ a.N*a.N := by
    rw [← packet_step]
    exact (Nat.add_le_add_left (count_part _ _ _) _).trans ha
  obtain ⟨u,hu,eu,cu,au⟩ := process_run h f1 tw.ready (p.job hj)
    ar1.start ar1.cap ar1.arity (by simp [min_eq_left hl]) ar1.radix sw hd
    (e.children.keep (ew 2 (by decide)) (ew 3 (by decide)))
    (by rw [ew 1 (by decide),e.ans]) hle
  rw [← packet_step] at cu au
  exact ⟨u,(hw.seq (.bind ee hu)).more (by simp [E.cost]; have := q.sp; omega),
    e.safe.trans (tw.trans eu),cu,au⟩

theorem batches_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (ar : ParentArgs base c k b r) (hc : Saved q m xs) (t : Loaded q m)
    (ha : m 1 0 + count (classify b xs) ≤ a.N*a.N) :
    ∃ u, Run a.w a.s (clear ▷ batches) r m u
      (25*k+10+xs.length/q.M*(2600*q.s+800*q.gates)) ∧ Safe q m u base c k ∧
      Children q u base c k b xs ∧ u 1 0=m 1 0 + count (classify b xs) := by
  obtain ⟨v,hv,ev⟩ := clear_run p.zone ar.start ar.cap ar.arity t
  have h0 : Partial q m v base c k b xs 0 := by
    refine ⟨ev.safe,?_,?_⟩
    · simp only [zero_mul,List.take_zero]; exact ev.children b
    simp [ev.ans,classify,count,pairs]
  have en := (p.sizeEval (m:=v) ar).div (f.em h) q.Mp
  obtain ⟨u,hu,eu⟩ := Run.loopState (i:=29) (p:=oneBatch)
    (fun j u => Partial q m u base c k b xs j) (2500*q.s+800*q.gates) en h0
    (fun j hj v e => oneBatch_run h f p ar hc e hj ha)
    (t:=9+xs.length/q.M*(2600*q.s+800*q.gates)) (by
      change 5+2+2*(xs.length/q.M)+xs.length/q.M*(2500*q.s+800*q.gates) ≤ _
      linarith [Nat.zero_le (xs.length/q.M),Nat.le_mul_of_pos_right (xs.length/q.M) q.sp])
  obtain ⟨tu,cu,au⟩ := eu
  rw [p.endAt,List.take_length] at cu au
  exact ⟨u,(hv.seq hu).more (by omega),tu,cu,au⟩

theorem Parent.positive (p : Parent a q base c k b xs) : 0 < xs.length/q.M := by
  have hp : 0 < xs.length := by rw [p.len]; exact Nat.mul_pos p.zone.kp p.zone.cp
  by_contra! he
  have e := p.endAt
  rw [show xs.length/q.M=0 from Nat.eq_zero_of_le_zero he,zero_mul] at e
  omega

theorem Parent.ratio (p : Parent a q base c k b xs) :
    xs.length/q.B = xs.length/q.M*q.s := by
  apply Nat.eq_of_mul_eq_mul_right q.Bp
  rw [p.full_words,Nat.mul_assoc]
  exact p.endAt.symm

theorem parent_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (ar : ParentArgs base c k b r) (hc : Holds q.R q.B (m 3) base xs) (t : Loaded q m)
    (ha : m 1 0 + count (classify b xs) ≤ a.N*a.N) :
    ∃ u, Run a.w a.s parentCode r m u (xs.length/q.M*(2800*q.s+800*q.gates)) ∧
      Loaded q u ∧ u 0=m 0 ∧ Region m u base (loc base c k) ∧
      Children q u base c k b xs ∧ u 1 0=m 1 0 + count (classify b xs) := by
  obtain ⟨v,hv,ev,sv⟩ := save_run h f p ar hc
  obtain ⟨u,hu,eu,cu,au⟩ := batches_run h f p ar sv (t.one ev (by decide))
    (by rw [ev 1 (by decide)]; exact ha)
  refine ⟨u,?_,eu.ready,eu.input.trans (ev 0 (by decide)),?_,cu,by rw [ev 1 (by decide)] at au; exact au⟩
  · unfold parentCode
    apply (hv.seq hu).more
    have he := Nat.le_mul_of_pos_left q.s p.positive
    rw [p.ratio]
    nlinarith [p.small,q.sp]
  intro i hi
  rw [eu.area i hi,ev 3 (by decide)]

end Fast.Tab
