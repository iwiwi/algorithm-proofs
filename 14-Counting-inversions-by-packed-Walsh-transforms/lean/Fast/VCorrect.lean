module

public import Fast.VUnpack

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d i j p n : ℕ} {xs ys : List ℕ}

theorem corrected_query (h : Fits a q) (f : Setup a q r) (g : Tab.Grid a b 1 p)
    (cfg : Context a xs b d) (hc : Streams q m xs b (b*d) 1 p)
    (rb : r 22=b) (rd : r 23=d) (rx : r 56=baseC q.toSlice)
    (hw : d ≤ 2^spanBits q.toSlice) :
    Query a xs b d m r corrected := by
  intro i hi v s t ht e
  let u := value xs i/b
  have hu : u < a.N := cfg.key hi
  have he := s.estimate u hu
  have hv := he.bound cfg.dp
  have hr := room hw
  have hx := (base_le q.toSlice).trans (q.R_lt.le.trans h.up)
  have hl : (xs.take i).length ≤ i := List.length_take_le _ _
  have eu : Eval a.w a.s t v (.reg 33) u := .regEq e.key (a.small hu.le)
  have ed : Eval a.w a.s t v (.reg 23) d :=
    .regEq ((ht _ (by decide)).trans rd) (a.small cfg.dn)
  have ec : Eval a.w a.s t v (.reg 56) (baseC q.toSlice) :=
    .regEq ((ht _ (by decide)).trans rx) (a.small hx)
  have eg := eu.load (b:=4) (Fits.place hu.le) rfl (a.linear (by omega))
  have ea := eg.add (ed.mul ed (a.small (by omega))) (a.linear (by omega))
  have ez := packed_read (v:=v) (d:=d) h f g cfg.perm
    (by unfold Streams at *; rw [s.stream]; exact hc) rb ht e hi
  have er := (((ea.add ec (a.linear (by omega))).sub ez).rem ec (base_pos _))
  exact (ea.sub er).change (he.recover cfg.dp hr)

def sliceCode : Code :=
  .bind 23 (pow2 (.reg 50)) (splitAll ▷ sweep corrected)

def sliceCost (a : Inv.Scale) (q : Modulus) := packedCost a q + 320*a.N

theorem slice_run (h : Fits a q) (f : Setup a q r) (t : Ready q m) (hy : Input a r m ys)
    (s : Strip a q (padded ys a.N) b d) (rb : r 22=b) (rd : r 50=d)
    (rx : r 56=baseC q.toSlice) (hw : d ≤ spanBits q.toSlice)
    (acc : Accounted a (padded ys a.N) b m) :
    ∃ v, Run a.w a.s sliceCode r m v (sliceCost a q) ∧ Ready q v ∧ v 0=m 0 ∧
      Accounted a (padded ys a.N) (b*2^d) v := by
  let xs := padded ys a.N
  have hn := s.width.trans (q.L_le_W.trans h.Wle)
  have ed : Eval a.w a.s r m (.reg 50) d := .regEq rd (a.small (hn.trans a.kn.le))
  have ew := ed.pow (a.shift hn)
  have f1 := f.extend 23 (2^d) (by decide)
  have hy1 := hy.set 23 (2^d) (by decide)
  obtain ⟨u,ru,eu⟩ := splitAll_run h f1 t hy1 s (by simp +decide [rb])
    (by simp +decide [rd]) put_eq (by simp +decide [rx]) hw
  have hu : Accounted a xs b u := by
    unfold Accounted
    rw [untouched ru (by decide : top splitAll < (9:Bank).val)]
    exact acc
  have g : Context a xs b (2^d) := ⟨s.perm,s.grid.bp,s.grid.bn,s.grid.dp,s.grid.dn⟩
  have f2 : Regs a b (2^d) (put r 23 (2^d)) :=
    ⟨f1.n,by simp +decide [rb],put_eq⟩
  have hq := corrected_query h f1 eu.layout g eu.lines f2.base f2.size
    (by simp +decide [rx]) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨v,rv,ev,av⟩ := sweep_run g f2 (hy1.keep eu.input) hu hq (by decide)
  refine ⟨v,(Run.bind ew (ru.seq rv)).more ?_,eu.ready.run rv (by decide),ev.trans eu.input,av⟩
  unfold sliceCost
  change 3+_+1 ≤ _
  have := a.npos
  omega

end Fast.Vec
