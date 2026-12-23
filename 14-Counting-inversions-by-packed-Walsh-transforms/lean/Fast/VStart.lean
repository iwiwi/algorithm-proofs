module

public import Fast.VScale

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def organize : Code := regroup ▷ shiftRows

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d p i j : ℕ} {xs ys : List ℕ}

theorem shift_run (h : Fits a q) (f : Setup a q r) (g : Tab.Grid a b d p)
    (hw : d*baseC q.toSlice ≤ q.R) (hp : xs.Perm (List.range a.N))
    (rb : r 22=b) (rd : r 23=d) (rp : r 24=p) (rx : r 56=baseC q.toSlice)
    (hc : Lines q.L q.B m xs b d p) :
    ∃ u, Run a.w a.s shiftRows r m u (100*a.N) ∧ Only 3 m u ∧
      Streams q u xs b (b*d) d p := by
  have es : Eval a.w a.s r m (E.reg 22*E.reg 23) (b*d) :=
    (Eval.regEq rb (a.small g.bn)).mul (.regEq rd (a.small g.dn)) (a.small g.size)
  have en : Eval a.w a.s (put r 31 (b*d)) m (.reg 24) p :=
    .regEq (by simp +decide [rp]) (a.small g.pn)
  let part (j : ℕ) (v : Heap) := Only 3 m v ∧ Streams q v xs b (b*d) d j ∧
    ∀ i, j ≤ i → i < p → Holds q.R q.B (v 3) (place i (b*d)) (row xs b d i)
  have start : part 0 m := ⟨Only.same _ _,by simp [Streams],fun i _ hi => hc i hi⟩
  have step (j : ℕ) (hj : j < p) (v : Heap) (e : part j v) :
      ∃ u, Run a.w a.s enlarge (put (put r 31 (b*d)) 27 j) v u (80*(b*d)) ∧ part (j+1) u := by
    obtain ⟨u,ru,eu,hu,ku⟩ := enlarge_run h (f.extend _ _ (by decide)) g hw hj hp put_eq
      (by simp +decide [rx]) (e.2.2 j le_rfl hj)
    refine ⟨u,ru,e.1.thenOf eu,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e'|rfl
      · apply (e.2.1 i e').congr q.Bp
        rw [stripe_length g hp (e'.trans hj)]
        exact ku i (e'.trans hj) (by omega)
      exact hu
    intro i hi hi'
    apply (e.2.2 i (by omega) hi').congr q.Bp
    rw [g.length hp hi']
    exact ku i hi' (by omega)
  obtain ⟨u,ru,eu,hu,_⟩ := Run.loopState part (80*(b*d)) en start step
    (t:=3+2*p+p*(80*(b*d))) le_rfl
  refine ⟨u,(Run.bind es ru).more ?_,eu,hu⟩
  change 3+_+1 ≤ _
  rw [Nat.mul_left_comm p 80,g.cover]
  have := g.pn
  have := a.npos
  omega

theorem organize_run (h : Fits a q) (f : Setup a q r) (g : Tab.Grid a b d p)
    (hw : d*baseC q.toSlice ≤ q.R) (hy : Input a r m ys) (t : Ready q m)
    (rb : r 22=b) (rd : r 23=d) (rp : r 24=p) (rx : r 56=baseC q.toSlice) :
    ∃ u, Run a.w a.s organize r m u (270*a.N) ∧ Ready q u ∧ u 0=m 0 ∧
      Streams q u (padded ys a.N) b (b*d) d p := by
  have hd := (Nat.le_mul_of_pos_right _ (base_pos _)).trans hw
  obtain ⟨v,rv,hv⟩ := regroup_run (f.mode h) g hd f.n rb rd rp hy t.toLoaded
  obtain ⟨u,ru,eu,hu⟩ := shift_run h f g hw hy.perm rb rd rp rx hv.words
  exact ⟨u,(rv.seq ru).more (by have := a.npos; omega),t.run (rv.seq ru) (by decide),
    (eu _ (by decide)).trans hv.input,hu⟩

def splitAll : Code :=
  (.bind 24 (E.reg 3 / (E.reg 22*E.reg 23)) organize) ▷ levels

def packedCost (a : Inv.Scale) (q : Modulus) :=
  300*a.N + q.L/q.h*(levelCost a q+60)

theorem splitAll_run (h : Fits a q) (f : Setup a q r) (t : Ready q m) (hy : Input a r m ys)
    (s : Strip a q (padded ys a.N) b d) (rb : r 22=b) (rd : r 50=d)
    (re : r 23=2^d) (rx : r 56=baseC q.toSlice) (hw : d ≤ spanBits q.toSlice) :
    ∃ v, Run a.w a.s splitAll r m v (packedCost a q) ∧
      Partway a q m v (padded ys a.N) b d 0 := by
  have ee : Eval a.w a.s r m (.reg 23) (2^d) := .regEq re (a.small s.grid.dn)
  have eb : Eval a.w a.s r m (.reg 22) b := .regEq rb (a.small s.grid.bn)
  have ep := f.en.div (eb.mul ee (a.small s.grid.size)) s.grid.sp
  have f1 := f.extend 24 (groups a b d) (by decide)
  have hc : 2^d*baseC q.toSlice ≤ q.R :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)).trans (space _)
  obtain ⟨u,hu,tu,eu,su⟩ := organize_run h f1 s.grid hc (hy.set _ _ (by decide)) t
    (by simp +decide [rb]) (by simp +decide [re]) put_eq (by simp +decide [rx])
  have g : Partway a q m u (padded ys a.N) b d d := ⟨tu,eu,s.grid,su⟩
  obtain ⟨v,hv,ev⟩ := levels_run h f s g rb rd rx hw
  refine ⟨v,((Run.bind ep hu).seq hv).more ?_,ev⟩
  unfold packedCost
  change (5+270*a.N+1)+_+1 ≤ _
  have := a.npos
  omega

end Fast.Vec
