module

public import Fast.Peel

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def chunks (x y : ℕ) := (x-1)/y+1

theorem chunks_pos (x y : ℕ) : 0 < chunks x y := Nat.succ_pos _
theorem chunk_index {x y i : ℕ} (hx : 0 < x) (hy : 0 < y) (hi : i < chunks x y) :
    i*y < x := by
  have := (Nat.le_div_iff_mul_le hy).mp (Nat.le_of_lt_succ hi)
  omega
theorem chunks_enough (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ chunks x y*y := by
  have := (Nat.div_lt_iff_lt_mul hy).mp (show (x-1)/y < chunks x y from Nat.lt_succ_self _)
  omega
theorem chunks_le {x y i : ℕ} (hx : 0 < x) (hy : 0 < y) (he : x ≤ i*y) :
    chunks x y ≤ i := by
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul hy]; omega

def stripTime (a : Inv.Scale) (q : Modulus) :=
  180*a.N + q.L/q.h*(stageTime a q+60)

def stripCode : Code :=
  (.bind 23 (pow2 (.reg 50)) <|
  .bind 24 (E.reg 3 / (E.reg 22*E.reg 23)) regroup) ▷ levels

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d e p i : ℕ} {xs ys : List ℕ}

theorem Slice.dividesL (q : Slice) : q.h ∣ q.L :=
  dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem chunks_eval {x y : ℕ} {u v : E} (ex : Eval a.w a.s r m u x)
    (ey : Eval a.w a.s r m v y) (hx : x ≤ a.N) (hy : 0 < y) :
    Eval a.w a.s r m (ceilE u v) (chunks x y) :=
  ((ex.sub .one).div ey hy).add .one (a.linear (by
    have := Nat.div_le_self (x-1) y; have := a.npos; omega))

theorem level_run (h : Fits a q) (f : Setup a q r) (s : Strip a q xs b d)
    (g : Reduced a q m u xs b d (d-i*q.h)) (rb : r 22=b) (rd : r 50=d)
    (hi : i < chunks d q.h)
    (ha : m 1 0 + pending xs b (2^d) (groups a b d) ≤ a.N*a.N) :
    ∃ v, Run a.w a.s level (put r 51 i) u v (stageTime a q + 50) ∧
      Reduced a q m v xs b d (d-(i+1)*q.h) := by
  have k := chunk_index s.pos q.hp hi
  have n := s.width.trans (q.L_le_W.trans (h.Wle.trans a.kn.le))
  have f' := f.extend 51 i (by decide)
  have ei : Eval a.w a.s (put r 51 i) u (.reg 51) i :=
    .regEq put_eq (a.small ((Nat.le_mul_of_pos_right _ q.hp).trans (k.le.trans n)))
  have ed : Eval a.w a.s (put r 51 i) u (.reg 50) d :=
    .regEq (by simp [rd]) (a.small n)
  have ee := ed.sub (ei.mul (f'.eh h) (a.small (k.le.trans n)))
  obtain ⟨v,hv,ev⟩ := peel_run h (f'.extend 52 _ (by decide)) s g
    (by simp +decide [rb]) put_eq (Nat.sub_le _ _) ha
  rw [Nat.succ_mul,← Nat.sub_sub]
  exact ⟨v,(Run.bind ee hv).more (by change 5+_+1 ≤ _; omega),ev⟩

theorem levels_run (h : Fits a q) (f : Setup a q r) (s : Strip a q xs b d)
    (g : Reduced a q m u xs b d d) (rb : r 22=b) (rd : r 50=d)
    (ha : m 1 0 + pending xs b (2^d) (groups a b d) ≤ a.N*a.N) :
    ∃ v, Run a.w a.s levels r u v (10+q.L/q.h*(stageTime a q+60)) ∧
      Loaded q v ∧ v 0=m 0 ∧ v 1 0=m 1 0 + pending xs b (2^d) (groups a b d) := by
  have hn := s.width.trans (q.L_le_W.trans (h.Wle.trans a.kn.le))
  have ed : Eval a.w a.s r u (.reg 50) d := .regEq rd (a.small hn)
  have ee := chunks_eval ed (f.eh h) hn q.hp
  have hl := chunks_le s.pos q.hp (s.width.trans (Nat.div_mul_cancel q.dividesL).ge)
  obtain ⟨v,hv,ev⟩ := Run.loopState (i:=51) (p:=level)
    (fun j v => Reduced a q m v xs b d (d-j*q.h)) (stageTime a q+50) ee
    (by simpa using g) (fun j hj z hz => level_run h f s hz rb rd hj ha)
    (t:=10+q.L/q.h*(stageTime a q+60)) (by
      change 7+2+2*(chunks d q.h)+chunks d q.h*(stageTime a q+50) ≤ _
      have := Nat.mul_le_mul_right (stageTime a q+60) hl
      nlinarith [chunks_pos d q.h])
  have he := ev.ans
  rw [Nat.sub_eq_zero_of_le (chunks_enough d q.hp),pow_zero,pending_end,add_zero] at he
  exact ⟨_,hv,ev.ready,ev.input,he⟩

theorem strip_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m) (hy : Input a r m ys)
    (s : Strip a q (padded ys a.N) b d) (rb : r 22=b) (rd : r 50=d)
    (ha : m 1 0 + pending (padded ys a.N) b (2^d) (groups a b d) ≤ a.N*a.N) :
    ∃ v, Run a.w a.s stripCode r m v (stripTime a q) ∧ Loaded q v ∧ v 0=m 0 ∧
      v 1 0=m 1 0 + pending (padded ys a.N) b (2^d) (groups a b d) := by
  have hn := s.width.trans (q.L_le_W.trans h.Wle)
  have ed : Eval a.w a.s r m (.reg 50) d := .regEq rd (a.small (hn.trans a.kn.le))
  have ew := ed.pow (a.shift hn)
  have f1 := f.extend 23 (2^d) (by decide)
  have eb : Eval a.w a.s (put r 23 (2^d)) m (.reg 22) b :=
    .regEq (by simp +decide [rb]) (a.small s.grid.bn)
  have ep := f1.en.div (eb.mul (.regEq put_eq ew.word) (a.small s.grid.size)) s.grid.sp
  have f2 := f1.extend 24 (groups a b d) (by decide)
  obtain ⟨u,hu,eu⟩ := regroup_run (f2.mode h) s.grid (Nat.pow_le_pow_right (by decide) s.width)
    f2.n (by simp +decide [rb]) (by simp) put_eq ((hy.set _ _ (by decide)).set _ _ (by decide)) t
  have g : Reduced a q m u (padded ys a.N) b d d :=
    ⟨eu.ready,eu.input,s.grid,eu.words,by rw [eu.total]⟩
  obtain ⟨v,hv,ev,iv,av⟩ := levels_run h f s g rb rd ha
  refine ⟨v,((Run.bind ew (.bind ep hu)).seq hv).more ?_,ev,iv,av⟩
  unfold stripTime
  change (3+(5+160*a.N+1)+1)+_+1 ≤ _
  have := a.np
  omega

end Fast.Tab
