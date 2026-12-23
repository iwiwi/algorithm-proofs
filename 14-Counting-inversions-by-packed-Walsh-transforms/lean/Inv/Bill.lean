module

public import Inv.RowState

@[expose] public section
namespace Inv.RAM
open E

/-- Bill the internal and cross-packet terms before increasing either counter. -/
def chargeCode : Code :=
  .store 1 0 (read 1 0 + read 5 (reg 25) + read 1 2 * read 6 (reg 25)) ▷
  .store 1 1 (read 1 1 + read 6 (reg 25)) ▷
  .store 1 2 (read 1 2 + read 7 (reg 25))

def outputCode : Code :=
  appendCode (reg 17) (read 1 1) (read 8 (reg 25)) ▷
  appendCode (reg 18) (read 1 2) (read 9 (reg 25)) ▷ chargeCode

variable {q : Scale} {m v u : Heap} {r : Tape} {a t c base i : Nat}
  {xs ys : List Nat} {e : Entry}

theorem Scale.cell0 (q : Scale) : 0 < q.s := Nat.mul_pos (by decide) q.npos
theorem Scale.cell1 (q : Scale) : 1 < q.s := by have := q.npos; unfold Scale.s; omega
theorem Scale.cell2 (q : Scale) : 2 < q.s := by have := q.npos; unfold Scale.s; omega

theorem Scale.ll (q : Scale) : q.L ≤ q.N := Nat.le_of_lt q.lkn

theorem Scale.addN {x y : Nat} (q : Scale) (hx : x ≤ q.N) (hy : y ≤ q.N) :
    x+y < 2^q.w := q.linear (by omega)

theorem Scale.output (q : Scale) {x y z f : Nat}
    (hx : x ≤ q.N*q.N) (hy : y ≤ q.N*q.N) (hz : z ≤ q.N*q.N) (hf : f ≤ q.N*q.N) :
    x+y+z+f < 2^q.w := by
  apply q.quadratic
  rw [Nat.mul_assoc]
  omega

def charged (m : Heap) (t : Nat) (a b : Entry) : Heap :=
  wr (wr (wr m 1 0 (t+a.cost + b.cost + a.hc*b.lc)) 1 1 (a.lc+b.lc)) 1 2 (a.hc+b.hc)

theorem runCharge {e1 e2 : Entry}
    (hi : i < q.s) (ri : r 25 = i) (he : peek m i = e2) (hfit : e2.Fits q)
    (ht : t ≤ q.N*q.N) (hc : e1.cost ≤ q.N*q.N) (hl : e1.lc ≤ q.N) (hh : e1.hc ≤ q.N)
    (ans : m 1 0 = t+e1.cost) (lc : m 1 1 = e1.lc) (hcount : m 1 2 = e1.hc) :
    Run q.w q.s chargeCode r m (charged m t e1 e2) 36 := by
  have bp := Scale.ll q
  have h2 := Nat.le_trans hfit.cost (Nat.mul_le_mul bp bp)
  have lp := Nat.le_trans hfit.lc bp
  have hp := Nat.le_trans hfit.hc bp
  have h4 := Scale.output q ht hc h2 (Nat.mul_le_mul hh lp)
  have hm : t+e1.cost < 2^q.w := by omega
  have hv : t+e1.cost+e2.cost < 2^q.w := by omega
  have addr (z : Heap) : Eval q.w q.s r z (reg 25) i := .regEq ri (q.addr hi)
  have f5 : m 5 i = e2.cost := congrArg Entry.cost he
  have f6 : m 6 i = e2.lc := congrArg Entry.lc he
  have f7 : m 7 i = e2.hc := congrArg Entry.hc he
  have w0 : Eval q.w q.s r m (read 1 0) (t+e1.cost) :=
    Eval.zero.load (Scale.cell0 q) ans hm
  have w2 : Eval q.w q.s r m (read 1 2) e1.hc :=
    (Eval.two (q:=q)).load (Scale.cell2 q) hcount (q.small hh)
  have c0 := (w0.add ((addr m).load hi f5 hfit.costWord) hv).add
    (w2.mul ((addr m).load hi f6 hfit.lcWord) (by omega)) h4
  refine Run.more (.seq (.store .zero (Scale.cell0 q) c0)
    (.seq (.store (.one (q:=q)) (Scale.cell1 q) ?_)
      (.store (.two (q:=q)) (Scale.cell2 q) ?_))) (by decide)
  · apply Eval.add _ _ (Scale.addN q hl lp)
    · exact (Eval.one (q:=q)).load (Scale.cell1 q) (by simp [lc]) (q.small hl)
    · exact (addr _).load hi (by simp +decide [f6]) hfit.lcWord
  · apply Eval.add _ _ (Scale.addN q hh hp)
    · exact (Eval.two (q:=q)).load (Scale.cell2 q) (by simp [hcount]) (q.small hh)
    · exact (addr _).load hi (by simp +decide [f7]) hfit.hcWord

theorem runOutput (args : RowArgs q a base c r)
    (ar : Area q base c) (hp : Portion q a c xs) (hd : Digits q.R ys)
    (hl : ys.length ≤ q.L) (h : Splitting q a base c t m xs)
    (ht : t ≤ q.N*q.N) (hi : i < q.s) (ri : r 25 = i) (he : peek m i = summary q.R a ys) :
    Run q.w q.s outputCode r m (addPacket q a base c t m xs ys) 140 := by
  have fit := summary_fits q a ys hd hl
  have f8 : m 8 i = pack q.R (low a ys) := congrArg Entry.lw he
  have f9 : m 9 i = pack q.R (upper a ys) := congrArg Entry.hw he
  have lh := length_split a ys
  have ll := hp.left
  have hh := hp.right
  have ln := Nat.le_trans ll ar.nl
  have hn := Nat.le_trans hh ar.nl
  have llb := ar.left
  have hhb := ar.right
  have cl := args.toConfig
  let u := pushed q m base (low a xs).length (pack q.R (low a ys))
  let v := pushed q u (base+4*c) (upper a xs).length (pack q.R (upper a ys))
  have ins1 : Run q.w q.s (appendCode (reg 17) (read 1 1) (read 8 (reg 25))) r m u 50 :=
    runAppend cl h.lo (hp.digits.low a) (hd.low a) (by omega) (by omega)
      (.regEq args.left (q.addr (by omega)))
      ((Eval.one (q:=q)).load (Scale.cell1 q) h.left (q.small ln))
      ((Eval.regEq (by simp [ri]) (q.addr hi)).load hi f8 fit.lwWord) (by decide)
  have hu : Holds q.R q.L (u 3) (base+4*c) (upper a xs) := by
    apply h.hi.congr q.lpos
    intro j _
    apply pushed_away
    have := ar.pos
    omega
  have ins2 : Run q.w q.s (appendCode (reg 18) (read 1 2) (read 9 (reg 25))) r u v 50 :=
    runAppend cl hu (hp.digits.upper a) (hd.upper a) (by rw [upper_length]; omega)
      (by rw [upper_length]; omega) (.regEq args.right (q.addr (by omega)))
      ((Eval.two (q:=q)).load (Scale.cell2 q) (by simp +decide [u,h.right])
        (by rw [upper_length]; exact q.small hn))
      ((Eval.regEq (by simp [ri]) (q.addr hi)).load hi (by simp +decide [u,f9]) fit.hwWord)
      (by decide)
  have hv : peek v i = summary q.R a ys := by simp +decide [v,u,peek]; exact he
  have hv1 : v 1 = m 1 := by simp +decide [v,u]
  have xsle := Nat.le_trans hp.len ar.length
  have charge := runCharge (e1 := summary q.R a xs) hi ri hv fit ht
    (Nat.le_trans (toll_le _ _) (Nat.mul_le_mul xsle xsle)) ln hn
    (by rw [hv1]; exact h.answer) (by rw [hv1]; exact h.left) (by rw [hv1]; exact h.right)
  exact (Run.seq ins1 (.seq ins2 charge)).more (by decide)

end Inv.RAM
