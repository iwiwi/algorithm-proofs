module

public import Fast.VLoad

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def adjust := pull ▷ collect ▷ patch ▷ refresh

def revise : Code :=
  .store 1 0 0 ▷ .repeat 29 (sizeE / E.reg 14) adjust

def distribute : Code := revise ▷ .store 1 0 0 ▷ clear ▷ batches

structure Prepared (q : Modulus) (m u : Heap) (b : ℕ) (xs : List ℕ) (i : ℕ) : Prop where
  ready : Ready q u
  input : u 0=m 0
  stream : u 3=m 3
  prefixWords : ∀ j, j < i*q.s → u 4 j=enc q.L (packet q.B (boosted q b xs) j)
  higher : u 1 0=carry q.toSlice b (xs.take (i*q.M))

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i b : ℕ} {xs : List ℕ}

theorem adjust_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (p' : Parent a q base c k b (boosted q b xs)) (ar : ParentArgs base c k b r)
    (hc : Holds q.R q.B (m 3) base xs) (hi : i < xs.length/q.M) (s : Prepared q m v b xs i) :
    ∃ u, Run a.w a.s adjust (put r 29 i) v u (240*q.s) ∧ Prepared q m u b xs (i+1) := by
  have f1 := f.extend 29 i (by decide)
  have ar1 := ar.set 29 i (by decide)
  have g := p.job hi
  obtain ⟨u,ru,eu,hu⟩ := pull_run (m:=v) h f1 p ar1 put_eq hi (by rw [s.stream]; exact hc)
  have tu := s.ready.one eu (by decide)
  have hd : Digits q.R (packet q.M xs i) := (p.bound.drop _).take _
  obtain ⟨w,rw,ew,hw⟩ := collect_run h f1 tu.toLoaded hu hd g.length g.value ar1.radix g.radix g.digit
  have tw := tu.one ew (by decide)
  have carryEq : w 1 0=carry q.toSlice b (xs.take (i*q.M)) := by
    rw [ew 1 (by decide),eu 1 (by decide),s.higher]
  obtain ⟨z,rz,ez⟩ := patch_run h f1 p p' put_eq hi tw
    (by intro j; rw [ew 5 (by decide),hu j]) hw carryEq
  have tz := tw.one ez.only (by decide)
  have rr := refresh_run h f1 p hi tz (by rw [ez.only 8 (by decide),hw])
    (by rw [ez.only 1 (by decide),carryEq])
  have he := ru.seq (rw.seq (rz.seq rr))
  refine ⟨_,he.more (by have := q.sp; omega),s.ready.run he (by decide),?_,?_,?_,by simp⟩
  · rw [wr_other (by decide : (0:Bank) ≠ 1),ez.only 0 (by decide),ew 0 (by decide),
      eu 0 (by decide),s.input]
  · rw [wr_other (by decide : (3:Bank) ≠ 1),ez.only 3 (by decide),ew 3 (by decide),
      eu 3 (by decide),s.stream]
  intro j hj
  rw [wr_other (by decide : (4:Bank) ≠ 1)]
  rw [Nat.succ_mul] at hj
  by_cases lt : j < i*q.s
  · rw [ez.kept _ (.inl lt),ew 4 (by decide),eu 4 (by decide),s.prefixWords _ lt]
  have he' := ez.atIndex ⟨j-i*q.s,by omega⟩
  simpa only [Nat.add_sub_of_le (show i*q.s ≤ j by omega)] using he'

theorem revise_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (p' : Parent a q base c k b (boosted q b xs)) (ar : ParentArgs base c k b r)
    (hc : Holds q.R q.B (m 3) base xs) (t : Ready q m) :
    ∃ u, Run a.w a.s revise r m u (15+xs.length/q.M*(250*q.s)) ∧
      Ready q u ∧ u 0=m 0 ∧ u 3=m 3 ∧ Saved q u (boosted q b xs) := by
  let w := wr m 1 0 0
  have e0 : Run a.w a.s (.store 1 0 0) r m w 3 := .store .zero h.room.space .zero
  have h0 : Prepared q m w b xs 0 :=
    ⟨t.run e0 (by decide),by simp +decide [w],by simp +decide [w],by simp,by simp [w,carry_empty]⟩
  have en := (p.sizeEval (m:=w) ar).div (f.em h) q.Mp
  obtain ⟨u,ru,eu⟩ := Run.loopState (p:=adjust) (i:=29) (fun i v => Prepared q m v b xs i)
    (240*q.s) en h0 (fun i hi v s => adjust_run h f p p' ar hc hi s)
    (t:=10+xs.length/q.M*(250*q.s)) (by
      change 5+2+2*(xs.length/q.M)+xs.length/q.M*(240*q.s) ≤ _
      have hx := Nat.le_mul_of_pos_right (xs.length/q.M) q.sp
      rw [Nat.mul_left_comm (xs.length/q.M) 240,Nat.mul_left_comm (xs.length/q.M) 250]
      omega)
  refine ⟨_,(e0.seq ru).more (by omega),eu.ready,eu.input,eu.stream,?_⟩
  intro j hj
  apply eu.prefixWords
  rw [← p.ratio]
  rw [boosted,boost_length] at hj
  by_contra! hh
  have h' := Nat.mul_le_mul_right q.B hh
  rw [p.full_words] at h'
  omega

theorem distribute_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (p' : Parent a q base c k b (boosted q b xs)) (ar : ParentArgs base c k b r)
    (hc : Holds q.R q.B (m 3) base xs) (t : Ready q m) :
    ∃ u, Run a.w a.s distribute r m u (xs.length/q.M*(3100*q.s+800*q.gates)) ∧
      Ready q u ∧ u 0=m 0 ∧ Region m u base (loc base c k) ∧
      Children q u base c k b (boosted q b xs) := by
  obtain ⟨v,rv,tv,ev,sv,pv⟩ := revise_run h f p p' ar hc t
  let w := wr v 1 0 0
  have h0 : Run a.w a.s (.store 1 0 0) r v w 3 := .store .zero h.room.space .zero
  have ha : w 1 0 + count (classify b (boosted q b xs)) ≤ a.N*a.N := by
    rw [show w 1 0=0 by simp [w],zero_add]
    apply (Inv.count_le _).trans
    simp only [classify,List.length_map]
    exact Nat.mul_le_mul p'.xn p'.xn
  obtain ⟨u,ru,eu,cu,_⟩ := batches_run h f p' ar (pv.keep (by simp +decide [w]))
    (tv.run h0 (by decide)).toLoaded ha
  have hr := rv.seq (h0.seq ru)
  refine ⟨u,hr.more ?_,t.run hr (by decide),?_,?_,cu⟩
  · rw [boosted,boost_length]
    have he := Nat.le_mul_of_pos_left q.s p.positive
    nlinarith [p.small,q.sp]
  · rw [eu.input]
    simp +decide [w,ev]
  intro j hj
  rw [eu.area j hj]
  simp +decide [w,sv]

end Fast.Vec
