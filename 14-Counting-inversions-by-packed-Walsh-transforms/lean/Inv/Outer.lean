module

public import Inv.Strip

@[expose] public section
namespace Inv

namespace Scale

def rounds (q : Scale) := (q.K-1)/q.L+1

variable (q : Scale)

theorem steps {i : Nat} (hi : i < q.rounds) : i*q.L < q.K := by
  have h := (Nat.le_div_iff_mul_le q.lpos).mp
    (show i ≤ (q.K-1)/q.L by exact Nat.le_of_lt_succ hi)
  have := q.pos
  omega

theorem finish : q.K ≤ q.rounds*q.L := by
  have h := (Nat.div_lt_iff_lt_mul q.lpos).mp
    (show (q.K-1)/q.L < q.rounds from Nat.lt_succ_self _)
  omega

theorem rounds_le : q.rounds ≤ q.L+4 := by
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul q.lpos,Nat.add_mul]
  have := q.kbound
  have := q.pos
  omega

theorem baseLevel {i d : Nat} (hi : i+d ≤ q.K) (hd : d ≤ q.L) :
    Level q (2^i) (2^d) (2^(q.K-(i+d))) := by
  refine ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),Nat.pow_pos (by decide),
    Nat.pow_le_pow_right (by decide) hd,?_⟩
  rw [← Nat.pow_add, ← Nat.pow_add,Nat.sub_add_cancel hi]
  rfl

end Scale
namespace RAM
open E

def widthExpr : E := reg 2 - (reg 2 - (reg 1 - reg 7 * reg 2))

def roundCode : Code :=
  .bind 8 (pow2 (reg 7 * reg 2)) <|
  .bind 9 widthExpr <|
  .bind 10 (pow2 (reg 9)) <|
  .bind 12 (reg 8 * reg 10) <|
  .bind 11 (reg 3 / reg 12) stripCode

def numRounds : E := (reg 1 - 1) / reg 2 + 1
def outerCode : Code := .repeat 7 numRounds roundCode

variable {q : Scale} {r : Tape} {m u : Heap} {i d : Nat} {ys : List Nat}

theorem runRound (cfg : Config q r) (rn : r 0 = ys.length) (ri : r 7 = i)
    (hi : i < q.rounds) (wd : d = min q.L (q.K-i*q.L))
    (hp : (padded ys q.N).Perm (List.range q.N)) (hy : ys.length ≤ q.N)
    (input : m 0 = start ys 0) (ht : Table q m)
    (hb : m 1 0 + pending (padded ys q.N) (2^(i*q.L)) (2^d)
      (2^(q.K-(i*q.L+d))) ≤ q.N*q.N) :
    ∃ v, Run q.w q.s roundCode r m v (720*q.N) ∧ Stable q m v ∧
      v 1 0 = m 1 0 + pending (padded ys q.N) (2^(i*q.L)) (2^d) (2^(q.K-(i*q.L+d))) := by
  let b := 2^(i*q.L)
  let p := 2^(q.K-(i*q.L+d))
  have hl := q.steps hi
  have hik := Nat.le_mul_of_pos_right i q.lpos
  have k := q.kn
  have l := q.lle
  have hd : d ≤ q.L := by omega
  have lay : Level q b (2^d) p := q.baseLevel (by omega) hd
  have ei : Eval q.w q.s r m (reg 7) i := .regEq ri (q.small (by omega))
  have eb := (ei.mul cfg.el (q.small (by omega))).pow (q.shift (by omega))
  let r1 := put r 8 b
  have g1 : Config q r1 := cfg.extend _ _ (by decide)
  have ed : Eval q.w q.s r1 m widthExpr d := by
    have ej : Eval q.w q.s r1 m (reg 7) i :=
      .regEq (by simp +decide [r1,ri]) (q.small (by omega))
    apply Eval.change (g1.el.sub (g1.el.sub (g1.ek.sub (ej.mul g1.el (q.small (by omega))))))
    omega
  let r2 := put r1 9 d
  have g2 : Config q r2 := g1.extend _ _ (by decide)
  have ea : Eval q.w q.s r2 m (pow2 (reg 9)) (2^d) :=
    (Eval.regEq put_eq (q.small (by omega))).pow (q.shift (by omega))
  let r3 := put r2 10 (2^d)
  have g3 : Config q r3 := g2.extend _ _ (by decide)
  have es : Eval q.w q.s r3 m (reg 8 * reg 10) (b*2^d) :=
    (Eval.regEq (by simp +decide [r3,r2,r1]) (q.small lay.bn)).mul
      (.regEq put_eq (q.small (Nat.le_trans lay.digit q.rn))) (q.small lay.size)
  let r4 := put r3 12 (b*2^d)
  have g4 : Config q r4 := g3.extend _ _ (by decide)
  have ep : Eval q.w q.s r4 m (reg 3 / reg 12) p := by
    apply Eval.change (g4.en.div (.regEq put_eq (q.small lay.size)) lay.sp)
    rw [← lay.cover,Nat.mul_div_cancel _ lay.sp]
  let r5 := put r4 11 p
  have gr : Groups q b (2^d) p r5 := by
    refine ⟨g4.extend _ _ (by decide),?_,?_,?_,?_⟩ <;>
      simp +decide [r5,r4,r3,r2,r1]
  have hd' : r5 9 = d := by simp +decide [r5,r4,r3,r2]
  have hn' : r5 0 = ys.length := by simp +decide [r5,r4,r3,r2,r1,rn]
  obtain ⟨v,hv,hf⟩ := runStrip gr hd' lay hd hp hy input hn' ht hb
  refine ⟨v, (Run.bind eb (.bind ed (.bind ea (.bind es (.bind ep hv))))).more ?_,hf⟩
  change 5 + (9 + (3 + (3 + (3 + 681*q.N + 1) + 1) + 1) + 1) + 1 ≤ _
  have := q.npos
  omega

structure AtRound (q : Scale) (ys : List Nat) (i : Nat) (v : Heap) : Prop where
  input : v 0 = start ys 0
  table : Table q v
  balance : v 1 0 + count (quotients (padded ys q.N) (2^min q.K (i*q.L))) = count ys

theorem roundStep (cfg : Config q r) (rn : r 0 = ys.length)
    (hp : (padded ys q.N).Perm (List.range q.N)) (hy : ys.length ≤ q.N)
    (hi : i < q.rounds) (h : AtRound q ys i m) :
    ∃ v, Run q.w q.s roundCode (put r 7 i) m v (720*q.N) ∧ AtRound q ys (i+1) v := by
  let d := min q.L (q.K-i*q.L)
  have hl := q.steps hi
  have hd : i*q.L+d = min q.K ((i+1)*q.L) := by rw [Nat.succ_mul]; unfold d; omega
  have lay := q.baseLevel (i:=i*q.L) (d:=d) (by omega) (by unfold d; omega)
  have he := h.balance
  rw [Nat.min_eq_right (by omega),pending_eq hp lay.bp lay.ap lay.cover] at he
  have hb := count_le ys
  have hm := Nat.mul_le_mul hy hy
  obtain ⟨v,hv,hs,hf⟩ := runRound (cfg.extend 7 i (by decide)) (by simp +decide [rn])
    put_eq hi (d:=d) rfl hp hy h.input h.table (by omega)
  refine ⟨v,hv,hs.input.trans h.input,hs.table,?_⟩
  rw [hf,← hd,Nat.pow_add]
  omega

theorem runOuter (cfg : Config q r) (rn : r 0 = ys.length)
    (hy : ys.length ≤ q.N) (hp : ys.Perm (List.range ys.length))
    (input : m 0 = start ys 0) (ht : Table q m) (zero : m 1 0 = 0) :
    ∃ v, Run q.w q.s outerCode r m v (3700*(q.N*q.L)) ∧ v 1 0 = count ys := by
  have perm := perm_pad hp hy
  have h0 : AtRound q ys 0 m := ⟨input,ht,by simp [zero,count_pad hp]⟩
  have he : Eval q.w q.s r m numRounds q.rounds := by
    refine ((cfg.ek.sub (.one (q:=q))).div cfg.el q.lpos).add (.one (q:=q)) ?_
    have := Nat.div_le_self (q.K-1) q.L
    have := q.kn
    exact q.small (by omega)
  have step := fun (i : Nat) (hi : i < q.rounds) (u : Heap) (hu : AtRound q ys i u) =>
    roundStep cfg rn perm hy hi hu
  have budget : numRounds.cost + 2 + 2*q.rounds + q.rounds*(720*q.N) ≤ 3700*(q.N*q.L) := by
    have h := q.rounds_le
    have hl := q.lpos
    have hn := Nat.le_mul_of_pos_right q.N hl
    have hw := Nat.le_mul_of_pos_left q.L q.npos
    have hz := Nat.mul_le_mul_left q.N h
    rw [Nat.mul_add] at hz
    change 7 + 2 + 2*q.rounds + _ ≤ _
    rw [Nat.mul_left_comm q.rounds 720,Nat.mul_comm q.rounds]
    omega
  obtain ⟨v,hv,hf⟩ := Run.loopState (AtRound q ys) (720*q.N) he h0 step budget
  have hz := hf.balance
  rw [Nat.min_eq_left q.finish,← Scale.N,quotients_finish perm,Nat.add_zero] at hz
  exact ⟨v,hv,hz⟩

end RAM
end Inv
