module

public import Fast.Bottom

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Number of groups for a given unresolved width. -/
def groups (a : Inv.Scale) (b e : ℕ) := a.N/(b*2^e)

def peel : Code :=
  .bind 24 (E.reg 3 / (E.reg 22 * pow2 (.reg 52))) <|
  .bind 25 (pow2 (E.reg 52 - E.reg 6)) <|
  .bind 26 (pow2 (E.reg 52 - (E.reg 52 - E.reg 6))) stage

def level : Code := .bind 52 (E.reg 50-E.reg 51*E.reg 6) peel
def ceilE (x y : E) := (x-1)/y+1
def levels : Code := .repeat 51 (ceilE (.reg 50) (.reg 6)) level

structure Strip (a : Inv.Scale) (q : Modulus) (xs : List ℕ) (b d : ℕ) : Prop where
  perm : xs.Perm (List.range a.N)
  full : q.M ∣ b
  pos : 0 < d
  width : d ≤ q.L
  grid : Grid a b (2^d) (groups a b d)

structure Reduced (a : Inv.Scale) (q : Modulus) (m v : Heap) (xs : List ℕ)
    (b d e : ℕ) : Prop where
  ready : Loaded q v
  input : v 0=m 0
  layout : Grid a b (2^e) (groups a b e)
  lines : Lines q.L q.B v xs b (2^e) (groups a b e)
  ans : v 1 0 + pending xs b (2^e) (groups a b e) =
    m 1 0 + pending xs b (2^d) (groups a b d)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d e p i : ℕ} {xs : List ℕ}

theorem Grid.groups_eq (g : Grid a b (2^e) p) : p=groups a b e := by
  unfold groups
  rw [← g.cover,Nat.mul_div_cancel _ g.sp]

theorem peel_run (h : Fits a q) (f : Setup a q r) (s : Strip a q xs b d)
    (g : Reduced a q m u xs b d e) (rb : r 22=b) (re : r 52=e)
    (he : e ≤ d) (ha : m 1 0 + pending xs b (2^d) (groups a b d) ≤ a.N*a.N) :
    ∃ v, Run a.w a.s peel r u v (stageTime a q + 40) ∧
      Reduced a q m v xs b d (e-q.h) := by
  let p := groups a b e
  let D := 2^(e-q.h)
  let k := 2^(e-(e-q.h))
  have de : D*k=2^e := by rw [show D*k=2^((e-q.h)+(e-(e-q.h))) from (pow_add _ _ _).symm,
    Nat.add_sub_of_le (Nat.sub_le _ _)]
  have hd : 0 < D := Nat.pow_pos (by decide)
  have hk : 0 < k := Nat.pow_pos (by decide)
  have ek : k ≤ q.s := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have ee := he.trans (s.width.trans (q.L_le_W.trans h.Wle))
  have grid : Grid a b (D*k) p := by rw [de]; exact g.layout
  have st : Stage a q b D k p xs :=
    ⟨grid,s.perm,s.full,ek,by rw [de]; exact Nat.pow_le_pow_right (by decide) (he.trans s.width)⟩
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
  have hp := pending_refine xs b p hd hk
  rw [de] at hp
  have h' : u 1 0+toll xs b D k p ≤ a.N*a.N := by
    have hz := g.ans
    change u 1 0 + pending xs b (2^e) p = _ at hz
    omega
  obtain ⟨v,hv,ev,iv,cv,av⟩ := stage_run h f3 st ar g.ready
    (by rw [de]; exact g.lines) h'
  have z := grid.next
  have heq : p*k=groups a b (e-q.h) := z.groups_eq
  refine ⟨v,(Run.bind ep (.bind ed (.bind el hv))).more ?_,ev,iv.trans g.input,
    heq ▸ z,heq ▸ cv,?_⟩
  · change 7+(5+(7+_+1)+1)+1 ≤ _
    omega
  rw [← heq,av,add_assoc,← hp]
  exact g.ans

end Fast.Tab
