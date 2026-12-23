module

public import Fast.Balance

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def mPower : E := pow2 (3*E.reg 6)
def unitE : E := pow2 17*(mPower*E.reg 6)
def widthE : E := 128*(mPower*(E.reg 6*E.reg 7))
def startFast : Code :=
  .bind 3 (pow2 (.reg 1)) <|
  .bind 7 (E.reg 1 / unitE) <|
  .bind 4 widthE <|
  .bind 5 (pow2 (.reg 4)) boot

variable {a : Inv.Scale} {q : Slice} {r : Tape} {m : Heap} {ys : List ℕ}

theorem m_eval (s : Balanced a q) (rh : r 6=q.h) :
    Eval a.w a.s r m mPower q.M := by
  have h := s.fits
  have e : Eval a.w a.s r m bottomWidth (3*q.h) := bottom_width h rh
  exact (e.pow (a.shift h.three)).change q.Mpow.symm

theorem unit_eval (s : Balanced a q) (rh : r 6=q.h) :
    Eval a.w a.s r m unitE (unit q.h) := by
  have h := s.fits
  have e : Eval a.w a.s r m (.reg 6) q.h :=
    .regEq rh (h.small (q.hs.trans q.s_lt).le)
  have ep : Eval a.w a.s r m (pow2 17) 131072 :=
    ((Eval.const (k:=17) (q:=a) (by decide)).pow
      (by unfold Inv.Scale.w; have := a.pos; omega)).change (by decide)
  have em := m_eval (m:=m) s rh
  have eh := em.mul e (a.small (q.Mtags.trans (h.Wle.trans a.kn.le)))
  have he : 131072*(q.M*q.h)=unit q.h := by rw [q.Mpow]; rfl
  have hb : unit q.h ≤ a.K := by rw [s.heightEq]; exact unit_fits (s.heightEq ▸ s.high)
  exact (ep.mul eh (a.small (he.le.trans (hb.trans a.kn.le)))).change he

theorem width_eval (s : Balanced a q) (rh : r 6=q.h) (rl : r 7=q.ell) :
    Eval a.w a.s r m widthE q.D := by
  have h := s.fits
  have e : Eval a.w a.s r m (.reg 6) q.h :=
    .regEq rh (h.small (q.hs.trans q.s_lt).le)
  have el : Eval a.w a.s r m (.reg 7) q.ell :=
    .regEq rl (h.small ((seed 7).small q .chunk).le)
  have hk : q.a ≤ a.N := (q.a_le_L.trans q.L_le_W).trans (h.Wle.trans a.kn.le)
  have ew := (m_eval s rh).mul (e.mul el (a.small hk)) (a.small (h.Wle.trans a.kn.le))
  exact (Eval.const (k:=128) (q:=a) (by decide)).mul ew (a.small (h.Dle.trans a.kn.le))

theorem startFast_run (s : Balanced a q) (hy : Input a r m ys) (rk : r 1=a.K) (rh : r 6=q.h) :
    ∃ v, Run a.w a.s startFast r m v (1300*a.N+countTime a q.field) ∧
      v 1 0=count (padded ys a.N) := by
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
  obtain ⟨v,hv,av⟩ := boot_run s.fits hr hy4
  refine ⟨v,(Run.bind en (.bind el (.bind ed (.bind et hv)))).more ?_,av⟩
  change 3+(13+(11+(3+(1200*a.N+countTime a q.field)+1)+1)+1)+1 ≤ _
  have := a.npos
  omega

end Fast.Tab
