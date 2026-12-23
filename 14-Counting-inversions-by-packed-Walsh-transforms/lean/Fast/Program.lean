module

public import Fast.Boot
public import Inv.Main

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- The bounded initial range uses the binary packet program. -/
def smallCode := findL ▷ .bind 2 scratch configure
def chooseCode := Code.branch (less (.reg 6) 64) smallCode startFast
def program := findK ▷ .bind 1 scratch (findHeight ▷ .bind 6 (.read 30 0) chooseCode)

def budget (a : Inv.Scale) :=
  if h : 64 ≤ height a then 1500*a.N+countTime a (chosen a h).field else 4400*(a.N*a.L)

variable {a : Inv.Scale} {r : Tape} {m : Heap} {ys : List ℕ}

theorem smallCode_run (rk : r 1=a.K) (hy : Input a r m ys)
    (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s smallCode r m v (4100*(a.N*a.L)) ∧ v 1 0=count ys := by
  obtain ⟨u,hu,iu,su⟩ := runFindL (q:=a) rk m
  have el : Eval a.w a.s r u scratch a.L := evalScratch su (Inv.RAM.Scale.ll a)
  obtain ⟨v,hv,av⟩ := runConfig (q:=a) (r:=put r 2 a.L)
    (by simp +decide [rk]) put_eq (by simp +decide [hy.n]) hy.enough hp (iu.trans hy.data)
  refine ⟨v,(hu.seq (.bind el hv)).more ?_,av⟩
  change 40*a.N+(2+4040*(a.N*a.L)+1)+1 ≤ _
  have := Nat.le_mul_of_pos_right a.N a.lpos
  have := a.npos
  omega

theorem from_bank (bank : m 0=start ys 0) (e : a=scale ys.length) (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s program (init ys.length) m v (budget a) ∧
      v 1 0=inversions ys := by
  let n := ys.length
  let r := init n
  let r1 := put r 1 a.K
  let r2 := put r1 6 (height a)
  have rn : r 0=ys.length := by simp [r,init,n]
  have hy : ys.length ≤ a.N := by rw [e]; exact (Inv.Scale.nlt _).le
  obtain ⟨u,hu,iu,su⟩ := runFindK rn m e
  have ek : Eval a.w a.s r u scratch a.K := evalScratch su a.kn.le
  obtain ⟨v,hv,ev,av⟩ := findHeight_run (a:=a) (r:=r1) put_eq u
  have el := (height_le a).trans a.kn.le
  have eh : Eval a.w a.s r1 v (.read 30 0) (height a) :=
    .load .zero (Fits.place (Nat.zero_le a.N)) av (a.small el)
  have et : Eval a.w a.s r2 v (.reg 6) (height a) := .regEq put_eq eh.word
  have ec : Eval a.w a.s r2 v 64 64 := Eval.const (by decide)
  have input : Input a r2 v ys :=
    ⟨by simp +decide [r2,r1,rn],hy,perm_pad hp hy,(ev 0 (by decide)).trans (iu.trans bank)⟩
  have rk : r2 1=a.K := by simp [r2,r1]
  rw [inversion_count,budget]
  split
  · rename_i h
    obtain ⟨z,hz,az⟩ := startFast_run (chosen_balanced h) input rk put_eq
    have ht : Run a.w a.s chooseCode r2 v z (3+(1300*a.N+countTime a (chosen a h).field)+1) :=
      Run.no (et.ge ec h) hz
    refine ⟨z,(hu.seq (.bind ek (hv.seq (.bind eh ht)))).more ?_,az.trans (count_pad hp _)⟩
    simp only [scratch,E.cost]
    have := a.npos
    omega
  rename_i h
  obtain ⟨z,hz,az⟩ := smallCode_run rk input hp
  have ht : Run a.w a.s chooseCode r2 v z (3+4100*(a.N*a.L)+1) :=
    Run.yes (et.lt ec (by omega)) (by decide) hz
  refine ⟨z,(hu.seq (.bind ek (hv.seq (.bind eh ht)))).more ?_,az⟩
  simp only [scratch,E.cost]
  have := Nat.le_mul_of_pos_right a.N a.lpos
  have := a.npos
  omega

theorem program_run (e : a=scale ys.length) (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s program (init ys.length) (start ys) v (budget a) ∧
      v 1 0=inversions ys :=
  from_bank rfl e hp

end Fast.Tab
