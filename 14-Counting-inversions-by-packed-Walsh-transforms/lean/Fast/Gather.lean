module

public import Fast.Regroup

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {w B b d p i x : ℕ} {xs ys : List ℕ}

theorem bucketRecord_run (g : Layout a w B b d p r) (h : Collected q w B m u xs b d p)
    (len : ∀ j, j < p → (row xs b d j).length ≤ b*d) (hx : x < a.N) (rx : r 32=x) :
    ∃ v, Run a.w a.s bucketRecord r u v 100 ∧ Collected q w B m v (xs++[x]) b d p := by
  have ex : Eval a.w a.s r u (.reg 32) x := .regEq rx (a.small hx.le)
  have es : Eval a.w a.s r u (.reg 31) (b*d) := .regEq g.rs (a.small g.grid.size)
  let j := x/(b*d)
  have hj := g.grid.index hx
  have hn := hj.le.trans g.grid.pn
  have er : Eval a.w a.s (put r 33 j) u (.reg 33) j := .regEq put_eq (a.small hn)
  have el := er.load (b:=2) (Fits.place hn) (h.lens j hj)
    (a.small ((len _ hj).trans g.grid.size))
  have g1 := (g.extend 33 j (by decide)).extend 34 (row xs b d j).length (by decide)
  have ins := placeRecord_run g1 hj (g.digits xs j) (len _ hj) (h.words j hj)
    hx (by simp +decide [rx]) (by simp [j]) put_eq
  exact ⟨_,(Run.bind (ex.div es g.grid.sp) (.bind el ins)).more (by decide),h.insert g hx len⟩

theorem readRecord_run (g : Layout a w B b d p r) (h : Collected q w B m u xs b d p)
    (len : ∀ j, j < p → (row xs b d j).length ≤ b*d)
    (hy : ys.length ≤ a.N) (input : m 0=start ys 0)
    (rn : r 0=ys.length) (ri : r 27=i) (hi : i < a.N)
    (hp : i < (padded ys a.N).length) (hx : (padded ys a.N)[i] < a.N) :
    ∃ v, Run a.w a.s readRecord r u v 110 ∧
      Collected q w B m v (xs++[(padded ys a.N)[i]]) b d p := by
  let x := (padded ys a.N)[i]
  have ei : Eval a.w a.s r u (.reg 27) i := .regEq ri (a.small hi.le)
  have en : Eval a.w a.s r u (.reg 0) ys.length := .regEq rn (a.small hy)
  obtain ⟨v,hv,hg⟩ := bucketRecord_run (g.extend 32 x (by decide)) h len hx put_eq
  refine ⟨v,?_,hg⟩
  by_cases h1 : i < ys.length
  · have he : u 0 i=x := by
      rw [h.input,input]
      simp only [start,ite_true,List.getElem?_eq_getElem h1,Option.getD_some,x,padded,
        List.getElem_append_left h1]
    exact (Run.yes (ei.lt en h1) (by decide)
      (.bind (ei.load (Fits.place hi.le) he (a.small hx.le)) hv)).more (by decide)
  · have hl := Nat.le_of_not_gt h1
    have he : i=x := by
      simp only [x,padded,List.getElem_append_right hl,List.getElem_range',Nat.one_mul]
      omega
    exact (Run.no (ei.ge en hl) (.bind (ei.change he) hv)).more (by decide)

structure Input (a : Inv.Scale) (r : Tape) (m : Heap) (ys : List ℕ) : Prop where
  n : r 0=ys.length
  enough : ys.length ≤ a.N
  perm : (padded ys a.N).Perm (List.range a.N)
  data : m 0=start ys 0

theorem Input.set (h : Input a r m ys) (j x : ℕ) (hj : 0 < j) : Input a (put r j x) m ys :=
  ⟨(put_ne (Nat.ne_of_lt hj)).trans h.n,h.enough,h.perm,h.data⟩

theorem Input.keep (h : Input a r m ys) (e : v 0=m 0) : Input a r v ys :=
  ⟨h.n,h.enough,h.perm,e.trans h.data⟩

theorem regroup_run (f : Mode a w B r) (g : Grid a b d p) (hw : d ≤ 2^w)
    (rn : r 3=a.N) (rb : r 22=b) (rd : r 23=d) (rp : r 24=p)
    (input : Input a r m ys) (t : Loaded q m) :
    ∃ u, Run a.w a.s regroup r m u (160*a.N) ∧ Collected q w B m u (padded ys a.N) b d p := by
  let r0 := put (put r 26 p) 28 0
  let r1 := put r0 31 (b*d)
  have ep : Eval a.w a.s r m (.reg 24) p := .regEq rp (a.small g.pn)
  have es : Eval a.w a.s r0 m (E.reg 22*E.reg 23) (b*d) :=
    (Eval.regEq (by simp +decide [r0,rb]) (a.small g.bn)).mul
      (.regEq (by simp +decide [r0,rd]) (a.small g.dn)) (a.small g.size)
  have lay : Layout a w B b d p r1 :=
    ⟨((f.set _ _ (by decide)).set _ _ (by decide)).set _ _ (by decide),g,hw,
      by simp +decide [r1,r0,rb],by simp +decide [r1,r0,rd],put_eq⟩
  obtain ⟨v,hv,ev⟩ := clear_run (r:=r1) g.zone (by simp [r1,r0]) put_eq (by simp [r1,r0]) t
  let X := padded ys a.N
  have hx : X.length=a.N := input.perm.length_eq.trans List.length_range
  have h0 : Collected q w B m v (X.take 0) b d p := by
    rw [List.take_zero]
    refine ⟨ev.safe.ready,ev.safe.input,ev.ans,fun i hi => (ev.zero i hi).1,?_⟩
    intro j hj
    exact Holds.empty f.bp (by simpa [loc] using (ev.zero j hj).2)
  have step (i : ℕ) (hi : i < a.N) (z : Heap) (hz : Collected q w B m z (X.take i) b d p) :
      ∃ w', Run a.w a.s readRecord (put r1 27 i) z w' 110 ∧
        Collected q w B m w' (X.take (i+1)) b d p := by
    have hi' : i < X.length := by omega
    rw [List.take_succ_eq_append_getElem hi']
    have hl := List.mem_range.mp (input.perm.mem_iff.mp (List.getElem_mem hi'))
    exact readRecord_run (lay.extend 27 i (by decide)) hz
      (fun j hj => g.prefixLength input.perm hj i) input.enough input.data
      (by simp +decide [r1,r0,input.n]) put_eq hi hi' hl
  have en : Eval a.w a.s r1 v (.reg 3) a.N :=
    .regEq (by simp +decide [r1,r0,rn]) (a.small (le_refl _))
  obtain ⟨z,run,out⟩ := Run.loopState (i:=27) (p:=readRecord) (t:=3+112*a.N)
    (fun i z => Collected q w B m z (X.take i) b d p) 110 en h0 step
    (by simp only [E.cost]; omega)
  rw [List.take_of_length_le hx.le] at out
  refine ⟨z,(Run.bind ep (.bind .zero (.bind es (hv.seq run)))).more ?_,out⟩
  change 1+(1+(3+(25*p+(3+112*a.N)+1)+1)+1)+1 ≤ _
  have := g.pn; have := a.npos; omega

end Fast.Tab
