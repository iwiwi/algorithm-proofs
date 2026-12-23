module

public import Fast.VStage

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def peel : Code :=
  .bind 24 (E.reg 3 / (E.reg 22 * pow2 (.reg 52))) <|
  .bind 25 (pow2 (E.reg 52 - E.reg 6)) <|
  .bind 26 (pow2 (E.reg 52 - (E.reg 52 - E.reg 6))) splitStage

def level : Code := .bind 52 (E.reg 50-E.reg 51*E.reg 6) peel
def levels : Code := .repeat 51 (ceilE (.reg 50) (.reg 6)) level

structure Partway (a : Inv.Scale) (q : Modulus) (m v : Heap) (xs : List ℕ)
    (b d e : ℕ) : Prop where
  ready : Ready q v
  input : v 0=m 0
  layout : Tab.Grid a b (2^e) (groups a b e)
  lines : Streams q v xs b (b*2^d) (2^e) (groups a b e)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d e p i : ℕ} {xs : List ℕ}

theorem peel_run (h : Fits a q) (f : Setup a q r) (s : Strip a q xs b d)
    (g : Partway a q m u xs b d e) (rb : r 22=b) (re : r 52=e)
    (he : e ≤ d) (rx : r 56=baseC q.toSlice) (hw : d ≤ spanBits q.toSlice) :
    ∃ v, Run a.w a.s peel r u v (levelCost a q + 40) ∧
      Partway a q m v xs b d (e-q.h) := by
  let p := groups a b e
  let D := 2^(e-q.h)
  let k := 2^(e-(e-q.h))
  have de : D*k=2^e := by rw [show D*k=2^((e-q.h)+(e-(e-q.h))) from (pow_add _ _ _).symm,
    Nat.add_sub_of_le (Nat.sub_le _ _)]
  have ek : k ≤ q.s := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have ee := he.trans (s.width.trans (q.L_le_W.trans h.Wle))
  have grid : Tab.Grid a b (D*k) p := by rw [de]; exact g.layout
  have old : Stage a q b D k p xs :=
    ⟨grid,s.perm,s.full,ek,by rw [de]; exact Nat.pow_le_pow_right (by decide) (he.trans s.width)⟩
  have st : Step a q xs b (b*2^d) D k p := by
    refine ⟨old,?_,?_⟩
    · rw [de]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (he.trans hw))).trans (space _)
    rw [de]
    exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ he)
  have hn : Eval a.w a.s r u (.reg 52) e := .regEq re (a.small (ee.trans a.kn.le))
  have eb : Eval a.w a.s r u (.reg 22) b := .regEq rb (a.small g.layout.bn)
  have ep : Eval a.w a.s r u (E.reg 3 / (E.reg 22*pow2 (.reg 52))) p :=
    f.en.div (eb.mul (hn.pow (a.shift ee)) (a.small g.layout.size)) g.layout.sp
  have f1 := f.extend 24 p (by decide)
  have e1 : Eval a.w a.s (put r 24 p) u (.reg 52) e :=
    .regEq (by simp +decide [re]) hn.word
  have ed := (e1.sub (f1.eh h)).pow (a.shift ((Nat.sub_le _ _).trans ee))
  have f2 := f1.extend 25 D (by decide)
  have e2 : Eval a.w a.s (put (put r 24 p) 25 D) u (.reg 52) e :=
    .regEq (by simp +decide [re]) hn.word
  have el := (e2.sub (e2.sub (f2.eh h))).pow (a.shift ((Nat.sub_le _ _).trans ee))
  have f3 := f2.extend 26 k (by decide)
  have ar : StageArgs b D k p (put (put (put r 24 p) 25 D) 26 k) := by
    constructor <;> simp +decide [rb]
  obtain ⟨v,hv,ev,iv,cv⟩ := stage_run h f3 st ar (by simp +decide [rx]) g.ready
    (by rw [de]; exact g.lines)
  have z := grid.next
  have heq : p*k=groups a b (e-q.h) := z.groups_eq
  refine ⟨v,(Run.bind ep (.bind ed (.bind el hv))).more ?_,ev,iv.trans g.input,
    heq ▸ z,heq ▸ cv⟩
  change 7+(5+(7+_+1)+1)+1 ≤ _
  omega

theorem level_run (h : Fits a q) (f : Setup a q r) (s : Strip a q xs b d)
    (g : Partway a q m u xs b d (d-i*q.h)) (rb : r 22=b) (rd : r 50=d)
    (hi : i < chunks d q.h)
    (rx : r 56=baseC q.toSlice) (hw : d ≤ spanBits q.toSlice) :
    ∃ v, Run a.w a.s level (put r 51 i) u v (levelCost a q + 50) ∧
      Partway a q m v xs b d (d-(i+1)*q.h) := by
  have k := chunk_index s.pos q.hp hi
  have n := s.width.trans (q.L_le_W.trans (h.Wle.trans a.kn.le))
  have f' := f.extend 51 i (by decide)
  have ei : Eval a.w a.s (put r 51 i) u (.reg 51) i :=
    .regEq put_eq (a.small ((Nat.le_mul_of_pos_right _ q.hp).trans (k.le.trans n)))
  have ed : Eval a.w a.s (put r 51 i) u (.reg 50) d :=
    .regEq (by simp [rd]) (a.small n)
  have ee := ed.sub (ei.mul (f'.eh h) (a.small (k.le.trans n)))
  obtain ⟨v,hv,ev⟩ := peel_run h (f'.extend 52 _ (by decide)) s g
    (by simp +decide [rb]) put_eq (Nat.sub_le _ _) (by simp +decide [rx]) hw
  rw [Nat.succ_mul,← Nat.sub_sub]
  exact ⟨v,(Run.bind ee hv).more (by change 5+_+1 ≤ _; omega),ev⟩

theorem levels_run (h : Fits a q) (f : Setup a q r) (s : Strip a q xs b d)
    (g : Partway a q m u xs b d d) (rb : r 22=b) (rd : r 50=d)
    (rx : r 56=baseC q.toSlice) (hw : d ≤ spanBits q.toSlice) :
    ∃ v, Run a.w a.s levels r u v (10+q.L/q.h*(levelCost a q+60)) ∧
      Partway a q m v xs b d 0 := by
  have hn := s.width.trans (q.L_le_W.trans (h.Wle.trans a.kn.le))
  have ed : Eval a.w a.s r u (.reg 50) d := .regEq rd (a.small hn)
  have ee := chunks_eval ed (f.eh h) hn q.hp
  have hl := chunks_le s.pos q.hp (s.width.trans (Nat.div_mul_cancel q.dividesL).ge)
  obtain ⟨v,hv,ev⟩ := Run.loopState (i:=51) (p:=level)
    (fun j v => Partway a q m v xs b d (d-j*q.h)) (levelCost a q+50) ee
    (by simpa using g) (fun j hj z hz => level_run h f s hz rb rd hj rx hw)
    (t:=10+q.L/q.h*(levelCost a q+60)) (by
      change 7+2+2*(chunks d q.h)+chunks d q.h*(levelCost a q+50) ≤ _
      have := Nat.mul_le_mul_right (levelCost a q+60) hl
      nlinarith [chunks_pos d q.h])
  rw [Nat.sub_eq_zero_of_le (chunks_enough d q.hp)] at ev
  exact ⟨_,hv,ev⟩

end Fast.Vec
