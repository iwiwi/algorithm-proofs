module

public import Fast.VFrame

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def dest : E := E.reg 29*E.reg 12+curr
def pull : Code := .repeat 40 (.reg 12) (.store 5 curr (.read 3 (E.reg 28+dest)))
def lifted : E := read 22 curr arg (.read 8 0) (.read 1 0)
def patch : Code := .repeat 40 (.reg 12) (.store 4 dest lifted)
def refresh : Code := .store 1 0 (lookup2 23 (.read 1 0) (.read 8 0))

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i b : ℕ} {xs : List ℕ}

theorem dest_eval (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (ri : r 29=i) (hi : i < xs.length/q.M) (j : Fin q.s) :
    Eval a.w a.s (put r 40 j.val) m curr j.val ∧
    Eval a.w a.s (put r 40 j.val) m dest (i*q.s+j.val) ∧ i*q.s+j.val ≤ a.N := by
  have hp := p.packet_pos hi j
  have hs : i*q.s+j.val ≤ a.N := (Nat.le_mul_of_pos_right _ q.Bp).trans (hp.le.trans p.xn)
  have he : i ≤ a.N := (Nat.le_mul_of_pos_right _ q.sp).trans (by omega)
  have ej : Eval a.w a.s (put r 40 j.val) m curr j.val := .regEq put_eq (a.small (by omega))
  have ei : Eval a.w a.s (put r 40 j.val) m (.reg 29) i :=
    .regEq (by simp +decide [ri]) (a.small he)
  exact ⟨ej,(ei.mul (h.rows (f.toCircuitRegs.extend 40 j.val (by decide))) (a.small (by omega))).add
    ej (a.small hs),hs⟩

theorem pull_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (ar : ParentArgs base c k b r) (ri : r 29=i) (hi : i < xs.length/q.M)
    (hc : Holds q.R q.B (m 3) base xs) :
    ∃ u, Run a.w a.s pull r m u (25*q.s) ∧ Only 5 m u ∧
      stored (q:=q) u (q.rows (packet q.M xs i)) := by
  obtain ⟨u,hu,eu⟩ := write_vector (r0:=40) (b:=5) (d:=0) (a:=curr)
    (f:=.read 3 (E.reg 28+dest))
    (q.rows (packet q.M xs i)) (h.rows (m:=m) f.toCircuitRegs) (fun j v hv _ => by
      simp only [zero_add]
      obtain ⟨ej,ez,hs⟩ := dest_eval (m:=v) h f p ri hi j
      have e : base+(i*q.s+j.val)<a.s := by
        have := p.zone.endAt; unfold Inv.Scale.s; have := a.npos; omega
      have eb : Eval a.w a.s (put r 40 j.val) v (.reg 28) base :=
        .regEq (by simp +decide [ar.start]) (a.addr (by omega))
      exact ⟨ej,Fits.place (by omega),(eb.add ez (a.addr e)).load e
        (by rw [hv 3 (by decide),hc _ (p.packet_pos hi j).le,p.packet_get]; rfl)
        (h.small ((q.rows_lt _ _).trans q.Wcap).le)⟩)
    (c:=25*q.s) (by
      change 1+2+2*q.s+q.s*(1+8+1) ≤ _
      have := q.sp; omega)
  exact ⟨_,hu,eu.only,fun j => by simpa using eu.atIndex j⟩

abbrev boosted (q : Modulus) (b : ℕ) (xs : List ℕ) := boost b (baseC q.toSlice) xs

theorem patch_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (p' : Parent a q base c k b (boosted q b xs))
    (ri : r 29=i) (hi : i < xs.length/q.M) (t : Ready q m)
    (hm : stored (q:=q) m (q.rows (packet q.M xs i)))
    (hz : m 8 0=enc q.h (classify b (packet q.M xs i)))
    (hc : m 1 0=carry q.toSlice b (xs.take (i*q.M))) :
    ∃ u, Run a.w a.s patch r m u (80*q.s) ∧
      Written m u 4 (i*q.s) (fun j : Fin q.s =>
        enc q.L (packet q.B (boosted q b xs) (i*q.s+j.val))) := by
  have g := p.job hi
  apply write_vector _ (h.rows f.toCircuitRegs)
  · intro j v hv _
    obtain ⟨ej,ez,hs⟩ := dest_eval (m:=v) h f p ri hi j
    have ew : Eval a.w a.s (put r 40 j.val) v arg (q.rows (packet q.M xs i) j) :=
      h.smallRead ej (j.isLt.trans q.s_lt) (by rw [hv 5 (by decide)]; exact hm j)
        ((q.rows_lt _ _).trans q.Wcap)
    have et : Eval a.w a.s (put r 40 j.val) v (.read 8 0)
        (enc q.h (classify b (packet q.M xs i))) :=
      h.smallRead .zero q.Upos (by rw [hv 8 (by decide),hz]) g.tag
    have ek : Eval a.w a.s (put r 40 j.val) v (.read 1 0)
        (carry q.toSlice b (xs.take (i*q.M))) :=
      h.smallRead .zero q.Upos (by rw [hv 1 (by decide),hc]) (carry_lt _ _ _)
    refine ⟨ez,Fits.place hs,?_⟩
    apply Eval.change (Recipe.eval4 replaceRow (t.one hv (by decide)).row h
      (f.extend 40 _ (by decide)).toFixed ej ew et ek (j.isLt.trans q.s_lt)
      ((q.rows_lt _ _).trans q.Wcap) g.tag (carry_lt _ _ _) j.isLt)
    exact (change_eq p.bound p'.bound g.length g.value j).trans (p'.packet_get i j)
  change 1+2+2*q.s+q.s*(5+_+1) ≤ _
  have he : lifted.cost ≤ 60 := by decide
  have hk := Nat.mul_le_mul_left q.s he
  rw [Nat.mul_add,Nat.mul_add]
  have := q.sp
  omega

theorem refresh_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (hi : i < xs.length/q.M) (t : Ready q m)
    (hz : m 8 0=enc q.h (classify b (packet q.M xs i)))
    (hc : m 1 0=carry q.toSlice b (xs.take (i*q.M))) :
    Run a.w a.s refresh r m
      (wr m 1 0 (carry q.toSlice b (xs.take ((i+1)*q.M)))) 60 := by
  have g := p.job hi
  have et : Eval a.w a.s r m (.read 8 0) (enc q.h (classify b (packet q.M xs i))) :=
    h.smallRead .zero q.Upos hz g.tag
  have ek : Eval a.w a.s r m (.read 1 0) (carry q.toSlice b (xs.take (i*q.M))) :=
    h.smallRead .zero q.Upos hc (carry_lt _ _ _)
  have e := Recipe.eval2 replaceCarry t.next h f.toFixed ek et (carry_lt _ _ _) g.tag trivial
  have eg := advance_eq g.value g.length (xs.take (i*q.M))
  rw [← packet_step] at eg
  exact (Run.store .zero h.room.space (e.change eg)).more (by decide)

end Fast.Vec
