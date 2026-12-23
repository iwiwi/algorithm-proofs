module

public import Fast.Strip

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def rounds (a : Inv.Scale) (q : Modulus) := chunks (a.K-3*q.h) q.L
def reached (a : Inv.Scale) (q : Modulus) (i : ℕ) := min a.K (3*q.h+i*q.L)
def chunkTime (a : Inv.Scale) (q : Modulus) := stripTime a q + 40

def roundCode : Code :=
  .bind 54 (bottomWidth + E.reg 53*E.reg 16) <|
  .bind 22 (pow2 (.reg 54)) <|
  .bind 50 (E.reg 16 - (E.reg 16 - (E.reg 1 - E.reg 54))) stripCode

def outer : Code := .repeat 53 (ceilE (E.reg 1-bottomWidth) (.reg 16)) roundCode
def countCode := bottom ▷ outer
def countTime (a : Inv.Scale) (q : Modulus) := 260*a.N + rounds a q*chunkTime a q

structure Counted (a : Inv.Scale) (q : Modulus) (m v : Heap) (xs : List ℕ) (i : ℕ) : Prop where
  ready : Loaded q v
  input : v 0=m 0
  eqn : v 1 0 + count (quotients xs (2^reached a q i)) = count xs

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d p i : ℕ} {xs ys : List ℕ}

theorem Fits.upper_pos (h : Fits a q) : 0 < a.K-3*q.h := by
  have := h.Dle
  have := q.h_le_W
  have := q.Wp
  unfold Slice.D at *
  omega

theorem Fits.roundIndex (h : Fits a q) (hi : i < rounds a q) :
    3*q.h+i*q.L < a.K := by
  have := chunk_index h.upper_pos q.Lp hi
  omega

theorem Fits.roundStrip (h : Fits a q) (hp : xs.Perm (List.range a.N))
    (hi : i < rounds a q) (hb : b=3*q.h+i*q.L) (hd : d=min q.L (a.K-b)) :
    Strip a q xs (2^b) d := by
  have he := h.roundIndex hi
  have H : 2^b * 2^d ∣ a.N := by
    rw [← pow_add]; exact Nat.pow_dvd_pow _ (by omega)
  have g : 0 < groups a (2^b) d := Nat.div_pos (Nat.le_of_dvd a.npos H) (by positivity)
  exact ⟨hp,by rw [q.Mpow]; exact Nat.pow_dvd_pow _ (by omega),
    by have := q.Lp; omega,by omega,by positivity,by positivity,g,Nat.div_mul_cancel H⟩

theorem round_run (h : Fits a q) (f : Setup a q r) (hy : Input a r m ys)
    (hi : i < rounds a q) (e : Counted a q m u (padded ys a.N) i) :
    ∃ v, Run a.w a.s roundCode (put r 53 i) u v (stripTime a q+30) ∧
      Counted a q m v (padded ys a.N) (i+1) := by
  let X := padded ys a.N
  let z := 3*q.h+i*q.L
  let d := min q.L (a.K-z)
  have s := h.roundStrip (b:=z) (d:=d) hy.perm hi rfl rfl
  have hz : z < a.K := h.roundIndex hi
  have he : reached a q i = z := min_eq_right hz.le
  have he' : reached a q (i+1)=z+d := by
    unfold reached d z
    rw [Nat.succ_mul i]; omega
  have hs := e.eqn
  rw [he,pending_eq hy.perm s.grid.bp s.grid.dp s.grid.cover] at hs
  have hn : count X ≤ a.N*a.N := by
    have h' := quotients_le hy.perm 1
    rw [quotients_one] at h'
    exact h'
  have ha : u 1 0+pending X (2^z) (2^d) (groups a (2^z) d) ≤ a.N*a.N := by
    unfold X at *
    omega
  have f0 := f.extend 53 i (by decide)
  have ht := (h.roundIndex hi).le.trans a.kn.le
  have ei : Eval a.w a.s (put r 53 i) u (.reg 53) i :=
    .regEq put_eq (a.small ((Nat.le_mul_of_pos_right _ q.Lp).trans (by omega)))
  have ez := (bottom_width h f0.rh).add ((ei.mul (f0.el h) (a.small (by omega)))) (a.small ht)
  have f1 := f0.extend 54 z (by decide)
  have eb : Eval a.w a.s (put (put r 53 i) 54 z) u (pow2 (.reg 54)) (2^z) :=
    (Eval.regEq put_eq (a.small ht)).pow (a.shift hz.le)
  have f2 := f1.extend 22 (2^z) (by decide)
  let r2 := put (put (put r 53 i) 54 z) 22 (2^z)
  have ex : Eval a.w a.s r2 u (.reg 54) z := .regEq (by simp [r2]) (a.small ht)
  have ed : Eval a.w a.s r2 u (E.reg 16-(E.reg 16-(E.reg 1-E.reg 54))) d :=
    ((f2.el h).sub ((f2.el h).sub (f2.ek.sub ex))).change (by unfold d; omega)
  have f3 := f2.extend 50 d (by decide)
  have hy3 : Input a (put r2 50 d) u ys :=
    ⟨by simp +decide [r2,hy.n],hy.enough,hy.perm,e.input.trans hy.data⟩
  obtain ⟨v,hv,ev,iv,av⟩ := strip_run h f3 e.ready hy3 s (by simp) put_eq ha
  refine ⟨v,(Run.bind ez (.bind eb (.bind ed hv))).more ?_,ev,iv.trans e.input,?_⟩
  · change 7+(3+(7+_+1)+1)+1 ≤ _; omega
  rw [he',pow_add]
  omega

theorem count_run (h : Fits a q) (f : Setup a q r) (hy : Input a r m ys)
    (t : Loaded q m) :
    ∃ v, Run a.w a.s countCode r m v (countTime a q) ∧ v 1 0=count (padded ys a.N) := by
  obtain ⟨u,hu,tu,iu,au⟩ := bottom_run h f t hy
  have h0 : Counted a q m u (padded ys a.N) 0 := by
    refine ⟨tu,iu,?_⟩
    simpa [reached,min_eq_right h.three,← q.Mpow] using au
  have en := chunks_eval (f.ek.sub (bottom_width (m:=u) h f.rh)) (f.el h)
    ((Nat.sub_le _ _).trans a.kn.le) q.Lp
  obtain ⟨v,hv,ev⟩ := Run.loopState (i:=53) (p:=roundCode)
    (fun j v => Counted a q m v (padded ys a.N) j) (stripTime a q+30)
    en h0 (fun j hj v e => round_run h f hy hj e)
    (t:=20+rounds a q*chunkTime a q) (by
      change 11+2+2*rounds a q+rounds a q*(stripTime a q+30) ≤
        20+rounds a q*(stripTime a q+40)
      linarith [Nat.zero_le (rounds a q)])
  have he : reached a q (rounds a q)=a.K := by
    have he : a.K-3*q.h ≤ rounds a q*q.L := chunks_enough _ q.Lp
    unfold reached
    omega
  have eq := ev.eqn
  erw [he,← Inv.Scale.N,quotients_finish hy.perm,add_zero] at eq
  exact ⟨v,(hu.seq hv).more (by unfold countTime; have := a.npos; omega),eq⟩

end Fast.Tab
