module

public import Inv.Search

@[expose] public section
namespace Inv.RAM
open E

/-- Generate the global table, initialize the answer and process the strips. -/
def compute : Code := tableCode ▷ .store 1 0 0 ▷ outerCode

/-- Derive the four powers needed in the loops. -/
def configure : Code :=
  .bind 3 (pow2 (reg 1)) <|
  .bind 4 (pow2 (reg 2)) <|
  .bind 5 (pow2 (reg 2 * reg 2)) <|
  .bind 6 (reg 5 * reg 4) compute

/-- A single program. Only register 0 and the input bank need initialization. -/
def program : Code :=
  findK ▷ .bind 1 scratch (findL ▷ .bind 2 scratch configure)

variable {q : Scale} {r : Tape} {m : Heap} {ys : List Nat}

theorem runCompute (cfg : Config q r) (rn : r 0 = ys.length)
    (hy : ys.length ≤ q.N) (hp : ys.Perm (List.range ys.length))
    (input : m 0 = start ys 0) :
    ∃ v, Run q.w q.s compute r m v (4020*(q.N*q.L)) ∧ v 1 0 = count ys := by
  obtain ⟨u,hu,ht,hi⟩ := runTable cfg.rr cfg.rt m
  obtain ⟨v,hv,hf⟩ := runOuter (m:=wr u 1 0 0) cfg rn hy hp
    (by simp +decide [hi,input]) (ht.store_kept (by decide)) (by simp)
  refine ⟨v,(hu.seq ((Run.store .zero (Scale.cell0 q) .zero).seq hv)).more ?_,hf⟩
  change 310*q.N + (3 + 3700*(q.N*q.L) + 1) + 1 ≤ _
  have := Nat.le_mul_of_pos_right q.N q.lpos
  have := q.npos
  omega

theorem runConfig (rk : r 1 = q.K) (rl : r 2 = q.L) (rn : r 0 = ys.length)
    (hy : ys.length ≤ q.N) (hp : ys.Perm (List.range ys.length))
    (input : m 0 = start ys 0) :
    ∃ v, Run q.w q.s configure r m v (4040*(q.N*q.L)) ∧ v 1 0 = count ys := by
  have ek : Eval q.w q.s r m (reg 1) q.K := .regEq rk (q.small (Nat.le_of_lt q.kn))
  have en := ek.pow (q.shift (Nat.le_refl _))
  let r3 := put r 3 q.N
  let r4 := put r3 4 q.R
  let r5 := put r4 5 q.D
  let r6 := put r5 6 q.T
  have el : Eval q.w q.s r3 m (reg 2) q.L :=
    .regEq (by simp +decide [r3,rl]) (q.small (Scale.ll q))
  have er := el.pow (q.shift q.lle)
  have el' : Eval q.w q.s r4 m (reg 2) q.L :=
    .regEq (by simp +decide [r4,r3,rl]) (q.small (Scale.ll q))
  have ed : Eval q.w q.s r4 m (pow2 (reg 2 * reg 2)) q.D := by
    apply Eval.change ((el'.mul el' (q.small (Nat.le_trans q.sqle
      (Nat.le_of_lt q.kn)))).pow (q.shift q.sqle))
    exact Nat.pow_mul 2 q.L q.L
  have et : Eval q.w q.s r5 m (reg 5 * reg 4) q.T := by
    apply Eval.change ((Eval.regEq put_eq (q.small q.dn)).mul
      (.regEq (by simp +decide [r4]) (q.small q.rn)) (q.prod (by have := q.dn; omega)
        (by have := q.rn; omega)))
    exact (Nat.pow_succ q.R q.L).symm
  have cfg : Config q r6 := by
    constructor <;> simp +decide [r6,r5,r4,r3,rk,rl]
  obtain ⟨v,hv,hf⟩ := runCompute cfg (by simp +decide [r6,r5,r4,r3,rn]) hy hp input
  refine ⟨v, (Run.bind en (.bind er (.bind ed (.bind et hv)))).more ?_,hf⟩
  change 3 + (3 + (5 + (3 + 4020*(q.N*q.L) + 1) + 1) + 1) + 1 ≤ _
  have := Nat.mul_pos q.npos q.lpos
  omega

theorem runProgram (hq : q = scale ys.length) (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run q.w q.s program (init ys.length) (start ys) v (4200*(q.N*q.L)) ∧
      v 1 0 = count ys := by
  let r := init ys.length
  have hy : ys.length ≤ q.N := by rw [hq]; exact Nat.le_of_lt (Scale.nlt _)
  have rn : r 0 = ys.length := by simp [r,init]
  obtain ⟨u,hu,h1,hk⟩ := runFindK rn (start ys) hq
  let r1 := put r 1 q.K
  let r2 := put r1 2 q.L
  obtain ⟨m,hm,h2,hl⟩ := runFindL (q:=q) (r:=r1) put_eq u
  obtain ⟨v,hv,hf⟩ := runConfig (q:=q) (r:=r2) (by simp +decide [r2,r1]) put_eq
    (by simp +decide [r2,r1,rn]) hy hp (h2.trans h1)
  have ek : Eval q.w q.s r u scratch q.K := evalScratch hk (Nat.le_of_lt q.kn)
  have el : Eval q.w q.s r1 m scratch q.L := evalScratch hl (Scale.ll q)
  refine ⟨v,(hu.seq (.bind ek (hm.seq (.bind el hv)))).more ?_,hf⟩
  change 40*q.N + (2 + (40*q.N + (2 + 4040*(q.N*q.L) + 1) + 1) + 1) + 1 ≤ _
  have := Nat.le_mul_of_pos_right q.N q.lpos
  have := q.npos
  omega

end Inv.RAM
