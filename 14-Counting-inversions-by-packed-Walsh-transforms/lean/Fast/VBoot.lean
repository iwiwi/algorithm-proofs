module

public import Fast.VRounds

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def invoke : Code := prepare library ▷ startCount
def boot := install invoke slots

variable {a : Inv.Scale} {q : Slice} {r : Tape} {m u v : Heap} {p : Code}
  {ys : List ℕ}

theorem invoke_run {q : Modulus} (h : Fits a q) (f : Setup a q r) (hy : Input a r m ys)
    (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s invoke r m v (1300*a.N+countTime a q) ∧
      Result ys v := by
  obtain ⟨u,hu,tu,iu,_⟩ := prepare_run h f.toFixed valid_library m
  obtain ⟨v,hv,av⟩ := startCount_run h f (hy.keep iu) (ready tu) hp
  exact ⟨v,(hu.seq hv).more (by
    change 1215*a.N+(20+countTime a q)+1 ≤ _; have := a.npos; omega),av⟩

theorem boot_run (h : Fits a q.field) (hr : Preset a q r) (hy : Input a r m ys)
    (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s boot r m v (1400*a.N+countTime a q.field) ∧
      Result ys v := by
  obtain ⟨v,hv,av⟩ := install_run (post:=fun v => Result ys v)
    (p:=invoke) (m:=m) h slots hr slots_good hr.provides
    (fun u e => invoke_run (m:=u) h hr.setup (ys:=ys)
      ⟨(assigned_first q r slots slots_good).trans hy.n,hy.enough,hy.perm,e.trans hy.data⟩ hp)
  exact ⟨v,hv.more (by
    change 14*(a.N+4)+(1300*a.N+countTime a q.field) ≤ _; have := a.npos; omega),av⟩

def startFast : Code :=
  .bind 3 (pow2 (.reg 1)) <|
  .bind 7 (E.reg 1 / unitE) <|
  .bind 4 widthE <|
  .bind 5 (pow2 (.reg 4)) boot

variable {a : Inv.Scale} {q : Slice} {r : Tape} {m : Heap} {ys : List ℕ}

theorem startFast_run (s : Balanced a q) (hy : Input a r m ys) (rk : r 1=a.K) (rh : r 6=q.h)
    (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s startFast r m v (1500*a.N+countTime a q.field) ∧
      Result ys v := by
  have ek : Eval a.w a.s r m (.reg 1) a.K := .regEq rk (a.small a.kn.le)
  have en := ek.pow (a.shift (le_refl _))
  let r1 := put r 3 a.N
  let r2 := put r1 7 q.ell
  let r3 := put r2 4 q.D
  let r4 := put r3 5 q.U
  have ek1 : Eval a.w a.s r1 m (.reg 1) a.K := .regEq (by simp +decide [r1,rk]) ek.word
  have eu := unit_eval (m:=m) (r:=r1) s (by simp +decide [r1,rh])
  have el := (ek1.div eu (unit_pos s.high)).change s.pieces.symm
  have ed := width_eval (m:=m) (r:=r2) s (by simp +decide [r2,r1,rh]) put_eq
  have et : Eval a.w a.s r3 m (pow2 (.reg 4)) q.U :=
    (Eval.regEq put_eq ed.word).pow (a.shift s.fits.Dle)
  have hr : Preset a q r4 := by
    constructor <;> simp +decide [r4,r3,r2,r1,rk,rh]
  have hy4 : Input a r4 m ys :=
    ⟨by simp +decide [r4,r3,r2,r1,hy.n],hy.enough,hy.perm,hy.data⟩
  obtain ⟨v,hv,av⟩ := boot_run s.fits hr hy4 hp
  refine ⟨v,(Run.bind en (.bind el (.bind ed (.bind et hv)))).more ?_,av⟩
  change 3+(13+(11+(3+(1400*a.N+countTime a q.field)+1)+1)+1)+1 ≤ _
  have := a.npos
  omega

end Fast.Vec
