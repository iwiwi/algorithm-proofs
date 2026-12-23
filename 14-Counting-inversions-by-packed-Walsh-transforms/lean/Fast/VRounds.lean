module

public import Fast.VCorrect

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def rounds (a : Inv.Scale) (q : Modulus) := chunks (a.K-3*q.h) (spanBits q.toSlice)
def reached (a : Inv.Scale) (q : Modulus) (i : ℕ) := min a.K (3*q.h+i*(spanBits q.toSlice))
def chunkTime (a : Inv.Scale) (q : Modulus) := sliceCost a q + 40

def roundCode : Code :=
  .bind 54 (bottomWidth + E.reg 53*E.reg 55) <|
  .bind 22 (pow2 (.reg 54)) <|
  .bind 50 (E.reg 55 - (E.reg 55 - (E.reg 1 - E.reg 54))) sliceCode

def outer : Code := .repeat 53 (ceilE (E.reg 1-bottomWidth) (.reg 55)) roundCode
def countCode := low bottomWidth ▷ outer ▷ sumCode
def countTime (a : Inv.Scale) (q : Modulus) := 100*a.N+960*q.h*a.N + rounds a q*chunkTime a q

structure Counted (a : Inv.Scale) (q : Modulus) (m v : Heap) (xs : List ℕ) (i : ℕ) : Prop where
  ready : Ready q v
  input : v 0=m 0
  eqn : Accounted a xs (2^reached a q i) v

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d p i : ℕ} {xs ys : List ℕ}

theorem roundIndex (h : Fits a q) (hi : i < rounds a q) :
    3*q.h+i*(spanBits q.toSlice) < a.K := by
  have := chunk_index h.upper_pos (span_pos q.toSlice) hi
  omega

theorem roundStrip (h : Fits a q) (hp : xs.Perm (List.range a.N))
    (hi : i < rounds a q) (hb : b=3*q.h+i*(spanBits q.toSlice)) (hd : d=min (spanBits q.toSlice) (a.K-b)) :
    Strip a q xs (2^b) d := by
  have he := roundIndex h hi
  have H : 2^b * 2^d ∣ a.N := by
    rw [← pow_add]; exact Nat.pow_dvd_pow _ (by omega)
  have g : 0 < groups a (2^b) d := Nat.div_pos (Nat.le_of_dvd a.npos H) (by positivity)
  exact ⟨hp,by rw [q.Mpow]; exact Nat.pow_dvd_pow _ (by omega),
    by have := (span_pos q.toSlice); omega,by have := span_small q.toSlice; omega,by positivity,by positivity,g,Nat.div_mul_cancel H⟩

theorem round_run (h : Fits a q) (f : Setup a q r) (hy : Input a r m ys)
    (rl : r 55=spanBits q.toSlice) (rx : r 56=baseC q.toSlice)
    (hi : i < rounds a q) (e : Counted a q m u (padded ys a.N) i) :
    ∃ v, Run a.w a.s roundCode (put r 53 i) u v (sliceCost a q+30) ∧
      Counted a q m v (padded ys a.N) (i+1) := by
  let z := 3*q.h+i*(spanBits q.toSlice)
  let d := min (spanBits q.toSlice) (a.K-z)
  have s := roundStrip (b:=z) (d:=d) h hy.perm hi rfl rfl
  have hz : z < a.K := roundIndex h hi
  have he : reached a q i = z := min_eq_right hz.le
  have he' : reached a q (i+1)=z+d := by
    unfold reached d z
    rw [Nat.succ_mul i]; omega
  have hs := e.eqn
  rw [he] at hs
  have el : Eval a.w a.s (put r 53 i) u (.reg 55) (spanBits q.toSlice) :=
    .regEq (by simp +decide [rl]) (a.small ((span_small _).trans
      (q.L_le_W.trans (h.Wle.trans a.kn.le))))
  have f0 := f.extend 53 i (by decide)
  have ht := (roundIndex h hi).le.trans a.kn.le
  have ei : Eval a.w a.s (put r 53 i) u (.reg 53) i :=
    .regEq put_eq (a.small ((Nat.le_mul_of_pos_right _ (span_pos q.toSlice)).trans (by omega)))
  have ez := (bottom_width h f0.rh).add ((ei.mul el (a.small (by omega)))) (a.small ht)
  have f1 := f0.extend 54 z (by decide)
  have eb : Eval a.w a.s (put (put r 53 i) 54 z) u (pow2 (.reg 54)) (2^z) :=
    (Eval.regEq put_eq (a.small ht)).pow (a.shift hz.le)
  have f2 := f1.extend 22 (2^z) (by decide)
  let r2 := put (put (put r 53 i) 54 z) 22 (2^z)
  have ex : Eval a.w a.s r2 u (.reg 54) z := .regEq (by simp [r2]) (a.small ht)
  have el' : Eval a.w a.s r2 u (.reg 55) (spanBits q.toSlice) :=
    .regEq (by simp +decide [r2,rl]) el.word
  have ed : Eval a.w a.s r2 u (E.reg 55-(E.reg 55-(E.reg 1-E.reg 54))) d :=
    (el'.sub (el'.sub (f2.ek.sub ex))).change (by unfold d; omega)
  have f3 := f2.extend 50 d (by decide)
  have hy3 : Input a (put r2 50 d) u ys :=
    ⟨by simp +decide [r2,hy.n],hy.enough,hy.perm,e.input.trans hy.data⟩
  obtain ⟨v,hv,ev,iv,av⟩ := slice_run h f3 e.ready hy3 s (by simp) put_eq
    (by simp +decide [rx]) (min_le_left _ _) hs
  refine ⟨v,(Run.bind ez (.bind eb (.bind ed hv))).more ?_,ev,iv.trans e.input,?_⟩
  · change 7+(3+(7+_+1)+1)+1 ≤ _; omega
  rw [he',pow_add]
  exact av


theorem count_run (h : Fits a q) (f : Setup a q r) (hy : Input a r m ys)
    (t : Ready q m) (hp : ys.Perm (List.range ys.length))
    (rl : r 55=spanBits q.toSlice) (rx : r 56=baseC q.toSlice) :
    ∃ v, Run a.w a.s countCode r m v (countTime a q) ∧ Result ys v := by
  obtain ⟨u,hu,iu,au⟩ := low_run hy f.n (fun _ => bottom_width h f.rh) h.three (by decide)
  have h0 : Counted a q m u (padded ys a.N) 0 := by
    refine ⟨t.run hu (by decide),iu,?_⟩
    simpa [reached,min_eq_right h.three] using au
  have el : Eval a.w a.s r u (.reg 55) (spanBits q.toSlice) :=
    .regEq rl (a.small ((span_small _).trans (q.L_le_W.trans (h.Wle.trans a.kn.le))))
  have en := chunks_eval (f.ek.sub (bottom_width (m:=u) h f.rh)) el
    ((Nat.sub_le _ _).trans a.kn.le) (span_pos q.toSlice)
  obtain ⟨v,hv,ev⟩ := Run.loopState (i:=53) (p:=roundCode)
    (fun j v => Counted a q m v (padded ys a.N) j) (sliceCost a q+30)
    en h0 (fun j hj v e => round_run h f hy rl rx hj e)
    (t:=20+rounds a q*chunkTime a q) (by
      change 11+2+2*rounds a q+rounds a q*(sliceCost a q+30) ≤
        20+rounds a q*(sliceCost a q+40)
      linarith [Nat.zero_le (rounds a q)])
  have he : reached a q (rounds a q)=a.K := by
    have he : a.K-3*q.h ≤ rounds a q*(spanBits q.toSlice) := chunks_enough _ (span_pos _)
    unfold reached
    omega
  have eq := ev.eqn
  erw [he] at eq
  obtain ⟨z,rz,ez⟩ := sum_run hp (hy.keep ev.input) f.n eq
  refine ⟨_,(hu.seq (hv.seq rz)).more ?_,ez⟩
  unfold countTime
  rw [← Nat.mul_assoc 320,show 320*3=960 by decide]
  have := a.npos
  omega

def startCount : Code :=
  .bind 55 (E.reg 16/4) <| .bind 56 (pow2 (3*E.reg 55)) countCode

theorem startCount_run (h : Fits a q) (f : Setup a q r) (hy : Input a r m ys)
    (t : Ready q m) (hp : ys.Perm (List.range ys.length)) :
    ∃ v, Run a.w a.s startCount r m v (20+countTime a q) ∧ Result ys v := by
  let l := spanBits q.toSlice
  have el : Eval a.w a.s r m (E.reg 16/4) l :=
    (f.el h).div (Eval.const (by decide)) (by decide)
  have he : 3*l ≤ a.K := by
    have hh := q.L_le_W.trans h.Wle
    unfold l spanBits
    omega
  have ed : Eval a.w a.s (put r 55 l) m (3*E.reg 55) (3*l) :=
    (Eval.const (by decide)).mul (.regEq put_eq el.word) (a.small (he.trans a.kn.le))
  have ec := ed.pow (a.shift he)
  have f1 := (f.extend 55 l (by decide)).extend 56 (baseC q.toSlice) (by decide)
  obtain ⟨u,ru,eu⟩ := count_run h f1 ((hy.set _ _ (by decide)).set _ _ (by decide))
    t hp (by simp; rfl) put_eq
  exact ⟨u,(Run.bind el (.bind ec ru)).more (by change 3+(5+_+1)+1 ≤ _; omega),eu⟩

end Fast.Vec
