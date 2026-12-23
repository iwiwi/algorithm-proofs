module

public import Fast.VBoot
public import Inv.Main

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- The bounded initial range uses one sweep per binary digit. -/
def smallCode : Code := .bind 3 (pow2 (.reg 1)) (low (.reg 1) ▷ sumCode)
def chooseCode := Code.branch (less (.reg 6) 64) smallCode startFast
def program := findK ▷ .bind 1 scratch (findHeight ▷ .bind 6 (.read 30 0) chooseCode)

def budget (a : Inv.Scale) :=
  if h : 64 ≤ height a then 1800*a.N+countTime a (chosen a h).field else 700*a.K*a.N

variable {a : Inv.Scale} {r : Tape} {m : Heap} {ys : List ℕ}

theorem smallCode_run (rk : r 1=a.K) (hy : Input a r m ys)
    (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s smallCode r m v (400*a.K*a.N) ∧ Result ys v := by
  have ek : Eval a.w a.s r m (.reg 1) a.K := .regEq rk (a.small a.kn.le)
  have en := ek.pow (a.shift le_rfl)
  have el (v : Heap) : Eval a.w a.s (put r 3 a.N) v (.reg 1) a.K :=
    .regEq (by simp +decide [rk]) ek.word
  have hy1 := hy.set 3 a.N (by decide)
  obtain ⟨u,ru,eu,au⟩ := low_run hy1 put_eq el le_rfl (by decide)
  obtain ⟨v,rv,av⟩ := sum_run hp (hy1.keep eu) put_eq au
  refine ⟨v,(Run.bind en (ru.seq rv)).more ?_,av⟩
  change 3+_+1 ≤ _
  rw [Nat.mul_assoc 400,Nat.mul_assoc 320]
  have := Nat.le_mul_of_pos_left a.N a.pos
  have := a.npos
  omega

theorem from_bank (bank : m 0=start ys 0) (e : a=scale ys.length) (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s program (init ys.length) m v (budget a) ∧
      Result ys v := by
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
  rw [budget]
  split
  · rename_i h
    obtain ⟨z,hz,az⟩ := startFast_run (chosen_balanced h) input rk put_eq hp
    have ht : Run a.w a.s chooseCode r2 v z (3+(1500*a.N+countTime a (chosen a h).field)+1) :=
      Run.no (et.ge ec h) hz
    refine ⟨z,(hu.seq (.bind ek (hv.seq (.bind eh ht)))).more ?_,az⟩
    simp only [scratch,E.cost]
    have := a.npos
    omega
  rename_i h
  obtain ⟨z,hz,az⟩ := smallCode_run rk input hp
  have ht : Run a.w a.s chooseCode r2 v z (3+400*a.K*a.N+1) :=
    Run.yes (et.lt ec (by omega)) (by decide) hz
  refine ⟨z,(hu.seq (.bind ek (hv.seq (.bind eh ht)))).more ?_,az⟩
  simp only [scratch,E.cost]
  rw [Nat.mul_assoc 400,Nat.mul_assoc 700]
  have := Nat.le_mul_of_pos_left a.N a.pos
  have := a.npos
  omega

theorem program_run (e : a=scale ys.length) (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s program (init ys.length) (start ys) v (budget a) ∧
      Result ys v :=
  from_bank rfl e hp


def onWords := ranking ▷ program

theorem onWords_run {xs : List ℕ} (e : a=scale xs.length)
    (hx : ∀ y ∈ xs, y < 2^a.w) :
    ∃ v, Run a.w a.s onWords (init xs.length) (start xs) v (3200*a.N+budget a) ∧
      Result xs v := by
  obtain ⟨w,ys,hw,sw,hl,hp,hc,he⟩ := ranking_run e hx
  obtain ⟨v,hv,ev⟩ := from_bank (a:=a) sw (by rw [hl,e]) hp
  rw [hl] at hv
  refine ⟨v,(hw.seq hv).more ?_,ev.scalar.trans hc,?_⟩
  · have := a.npos
    omega
  intro i hi
  have hi' : i < ys.length := by omega
  rw [ev.entries _ hi',atScale_one _ _ hi'.le,atScale_one _ _ hi.le]
  apply total_congr
  intro j hj
  exact if_congr (he j i hj hi) rfl rfl

end Fast.Vec
