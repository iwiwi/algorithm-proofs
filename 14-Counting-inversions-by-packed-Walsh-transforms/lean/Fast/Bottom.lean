module

public import Fast.Gather

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def bottomWidth := 3*E.reg 6
def bottomAddr := 4*(E.reg 27*E.reg 14)
def addBottom : Code :=
  .store 1 0 (answer+lookup2 21 bottomWidth (.read 3 bottomAddr))
def bottomLoop : Code := .store 1 0 0 ▷ .repeat 27 (.reg 24) addBottom
def bottom : Code :=
  .bind 22 1 <| .bind 23 (.reg 14) <| .bind 24 (E.reg 3/E.reg 14) <|
  (.bind 13 (.reg 14) (.bind 16 bottomWidth regroup)) ▷ bottomLoop

variable {a : Inv.Scale} {q : Modulus} {m u : Heap} {r : Tape} {p j : ℕ} {xs ys : List ℕ}

theorem Fits.three (h : Fits a q) : 3*q.h ≤ a.K :=
  h.wl (by have := q.h_le_W; omega)

theorem Fits.bottomGrid (h : Fits a q) : Grid a 1 q.M (a.N/q.M) := by
  have dv : q.M ∣ a.N := by rw [q.Mpow]; exact Nat.pow_dvd_pow _ h.three
  exact ⟨by decide,q.Mp,Nat.div_pos (Nat.le_of_dvd a.npos dv) q.Mp,
    by rw [one_mul,Nat.div_mul_cancel dv]⟩

theorem Fits.bottomMode (h : Fits a q) :
    Mode a (3*q.h) q.M (put (put r 13 q.M) 16 (3*q.h)) :=
  ⟨put_eq,by simp, Nat.mul_pos (by decide) q.hp,q.Mp,
    h.wl (by rw [Nat.mul_left_comm]; have := q.Mtags; omega)⟩

theorem bottom_width (h : Fits a q) (rh : r 6=q.h) :
    Eval a.w a.s r m bottomWidth (3*q.h) :=
  (Eval.const (k:=3) (q:=a) (by decide)).mul (.regEq rh (h.small (q.hs.trans q.s_lt).le))
    (a.small (h.three.trans a.kn.le))

theorem bottom_value (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (g : Grid a 1 q.M p) (hx : xs.Perm (List.range a.N))
    (hc : Lines (3*q.h) q.M m xs 1 q.M p) (hj : j < p) (rj : r 27=j) :
    Eval a.w a.s r m (lookup2 21 bottomWidth (.read 3 bottomAddr)) (count (row xs 1 q.M j)) := by
  let w := 3*q.h
  let z := row xs 1 q.M j
  have hd : Digits (2^w) z := fun _ e => (row_lt q.Mp e).trans_le q.Mpow.le
  have e : z.length=q.M := by simpa [z] using g.length hx hj
  have hjn : j*q.M ≤ a.N := by simpa using (Nat.mul_le_mul_right (1*q.M) hj.le).trans g.cover.le
  have he := evalPlace j q.M (m:=m) (.regEq rj (a.small (hj.le.trans g.pn))) (f.em h) hjn
  have hz := hc j hj 0 (by simp)
  have ez : m 3 (place j q.M) = enc w z := by
    change m 3 _ = pack _ (packet _ z 0) at hz
    simpa [enc,w,packet,e,List.take_of_length_le e.le] using hz
  have hu : enc w z < q.U := by
    have hh := enc_le hd
    rw [e] at hh
    exact hh.trans (q.cap_lt (by unfold w; rw [Nat.mul_left_comm]; have := q.Mtags; omega))
  have ep : place j q.M < a.s := by unfold place Inv.Scale.s; have := a.npos; omega
  have ed := he.load ep ez (h.small hu.le)
  have ew := bottom_width (m:=m) h f.rh
  apply Eval.change (Recipe.eval2 localCount t.localCount h f.toFixed ew ed
    (q.word_lt (by have := q.h_le_W; omega)) hu (le_refl _))
  have ec := inside_enc hd
  rw [e] at ec
  exact ec

theorem bottomLoop_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (g : Grid a 1 q.M p) (hx : xs.Perm (List.range a.N))
    (hc : Lines (3*q.h) q.M m xs 1 q.M p) (rp : r 24=p) :
    ∃ v, Run a.w a.s bottomLoop r m v (50*a.N) ∧ Only 1 m v ∧
      v 1 0=pending xs 1 q.M p := by
  let m₀ := wr m 1 0 0
  have h0 : Run a.w a.s (.store 1 0 0) r m m₀ 3 := .store .zero h.room.space .zero
  let P (j : ℕ) (v : Heap) := Only 1 m v ∧ v 1 0=pending xs 1 q.M j
  have p0 : P 0 m₀ := ⟨Only.wrote _ _ _ _,by simp [m₀,pending]⟩
  have ep : Eval a.w a.s r m₀ (.reg 24) p := .regEq rp (a.small g.pn)
  obtain ⟨v,hv,ev,av⟩ := Run.loopState (i:=27) (p:=addBottom) P 40 ep p0
    (fun j hj v e => by
      have cv : Lines (3*q.h) q.M v xs 1 q.M p := by
        unfold Lines; rw [e.1 3 (by decide)]; exact hc
      have ez := bottom_value h (f.extend 27 j (by decide)) (t.one e.1 (by decide)) g hx cv hj put_eq
      have ht : pending xs 1 q.M (j+1) ≤ a.N*a.N := (total_prefix hj).trans (g.bounded hx)
      have hs : pending xs 1 q.M (j+1)=pending xs 1 q.M j + count (row xs 1 q.M j) :=
        total_succ _ _
      have ea : Eval a.w a.s (put r 27 j) v answer (pending xs 1 q.M j) :=
        .load .zero h.room.space e.2 (answerSmall (by omega))
      have es := (ea.add ez (answerSmall (by omega))).change hs.symm
      exact ⟨_,(Run.store .zero h.room.space es).more (by decide),
        e.1.thenOf (Only.wrote _ _ _ _),by simp⟩)
    (t:=46*a.N) (by simp only [E.cost]; have := g.pn; have := a.npos; omega)
  exact ⟨_,(h0.seq hv).more (by have := a.npos; omega),ev,av⟩

theorem bottom_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (hy : Input a r m ys) :
    ∃ v, Run a.w a.s bottom r m v (230*a.N) ∧ Loaded q v ∧ v 0=m 0 ∧
      v 1 0 + count (quotients (padded ys a.N) q.M) = count (padded ys a.N) := by
  let p := a.N/q.M
  let r1 := put r 22 1
  let r2 := put r1 23 q.M
  let r3 := put r2 24 p
  let r4 := put r3 13 q.M
  let r5 := put r4 16 (3*q.h)
  have f1 := f.extend 22 1 (by decide)
  have f2 := f1.extend 23 q.M (by decide)
  have f3 := f2.extend 24 p (by decide)
  have e1 : Eval a.w a.s r m 1 1 := .one
  have e2 := f1.em (m:=m) h
  have e3 := f2.en.div (m:=m) (f2.em h) q.Mp
  have e4 := f3.em (m:=m) h
  have e5 : Eval a.w a.s r4 m bottomWidth (3*q.h) :=
    bottom_width h (by simp +decide [r4,r3,r2,r1,f.rh])
  have hy5 : Input a r5 m ys :=
    ⟨by simp +decide [r5,r4,r3,r2,r1,hy.n],hy.enough,hy.perm,hy.data⟩
  obtain ⟨u,hu,eu⟩ := regroup_run (r:=r5) h.bottomMode h.bottomGrid q.Mpow.le
    (by simp +decide [r5,r4,r3,r2,r1,f.n]) (by simp +decide [r5,r4,r3,r2,r1])
    (by simp +decide [r5,r4,r3,r2]) (by simp +decide [r5,r4,r3,p]) hy5 t
  obtain ⟨v,hv,ev,av⟩ := bottomLoop_run h f3 eu.ready h.bottomGrid hy.perm eu.words put_eq
  refine ⟨v,(Run.bind e1 (.bind e2 (.bind e3 ((Run.bind e4 (.bind e5 hu)).seq hv)))).more ?_,
    eu.ready.one ev (by decide),(ev 0 (by decide)).trans eu.input,?_⟩
  · change 1+(1+(3+((1+(3+160*a.N+1)+1)+50*a.N+1)+1)+1)+1 ≤ _
    have := a.npos; omega
  have g := h.bottomGrid
  have z := pending_eq hy.perm g.bp g.dp g.cover
  rw [quotients_one,one_mul] at z
  rw [av,add_comm,z]

end Fast.Tab
