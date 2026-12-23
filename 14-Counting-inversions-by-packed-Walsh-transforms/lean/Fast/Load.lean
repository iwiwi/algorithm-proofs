module

public import Fast.Parent

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def saveCode : Code :=
  .repeat 40 (sizeE/E.reg 13) (.store 4 curr (.read 3 (E.reg 28 + curr)))

def loadCode : Code :=
  .repeat 40 (.reg 12) (.store 5 curr (.read 4 (E.reg 29*E.reg 12+curr)))

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i j b : ℕ} {xs : List ℕ}

theorem save_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (ar : ParentArgs base c k b r) (hc : Holds q.R q.B (m 3) base xs) :
    ∃ u, Run a.w a.s saveCode r m u (20*(xs.length/q.B+1)) ∧ Only 4 m u ∧ Saved q u xs := by
  have en := (p.sizeEval (m:=m) ar).div (f.eb h) q.Bp
  obtain ⟨u,hu,eu⟩ := write_vector (r0:=40) (b:=4) (d:=0) (a:=curr)
    (f:=.read 3 (E.reg 28+curr))
    (fun i => enc q.L (packet q.B xs i.val)) en (fun i v hv _ => by
      simp only [zero_add]
      have hi := i.isLt.trans_le ((Nat.div_le_self xs.length q.B).trans p.xn)
      have hl := (Nat.mul_le_mul_right q.B i.isLt.le).trans p.full_words.le
      have hs : base+i.val < a.s := by
        have := p.zone.endAt; unfold Inv.Scale.s; omega
      have ei : Eval a.w a.s (put r 40 i.val) v curr i.val := .regEq put_eq (a.small hi.le)
      have eb : Eval a.w a.s (put r 40 i.val) v (.reg 28) base :=
        .regEq (by simp +decide [ar.start]) (a.addr (by omega))
      exact ⟨ei,Fits.place hi.le,(eb.add ei (a.addr hs)).load hs
        (by rw [hv 3 (by decide)]; exact hc _ hl)
        (h.small ((p.small_word i.val).trans q.Wcap).le)⟩)
    (c:=20*(xs.length/q.B+1)) (by
      change 5+2+2*(xs.length/q.B)+xs.length/q.B*(1+4+1) ≤ _
      linarith [Nat.zero_le (xs.length/q.B)])
  refine ⟨_,hu,eu.only,?_⟩
  intro i hi
  have he : i < xs.length/q.B := by
    by_contra! hh
    have h' := Nat.mul_le_mul_right q.B hh
    rw [p.full_words] at h'
    omega
  simpa using eu.atIndex ⟨i,he⟩

theorem load_run (h : Fits a q) (f : Setup a q r) (p : Parent a q base c k b xs)
    (ri : r 29=i) (hi : i < xs.length/q.M) (hc : Saved q m xs) :
    ∃ u, Run a.w a.s loadCode r m u (20*q.s) ∧ Only 5 m u ∧
      stored (q:=q) u (q.rows (packet q.M xs i)) := by
  obtain ⟨u,hu,eu⟩ := write_vector (r0:=40) (b:=5) (d:=0) (a:=curr)
    (f:=.read 4 (E.reg 29*E.reg 12+curr))
    (q.rows (packet q.M xs i)) (h.rows (m:=m) f.toCircuitRegs) (fun j v hv _ => by
      simp only [zero_add]
      have hj := (j.isLt.trans q.s_lt).trans_le h.up
      have hp := p.packet_pos hi j
      have hs : i*q.s+j.val ≤ a.N := (Nat.le_mul_of_pos_right _ q.Bp).trans
        (hp.le.trans p.xn)
      have he : i ≤ a.N := (Nat.le_mul_of_pos_right _ q.sp).trans (by omega)
      have ej : Eval a.w a.s (put r 40 j.val) v curr j.val := .regEq put_eq (a.small hj.le)
      have ei : Eval a.w a.s (put r 40 j.val) v (.reg 29) i :=
        .regEq (by simp +decide [ri]) (a.small he)
      have ez := (ei.mul (h.rows (f.toCircuitRegs.extend 40 j.val (by decide))) (a.small (by omega))).add
        ej (a.small hs)
      exact ⟨ej,Fits.place hj.le,ez.load (Fits.place hs)
        (by rw [hv 4 (by decide),hc _ hp,p.packet_get])
        (h.small ((q.rows_lt _ _).trans q.Wcap).le)⟩)
    (c:=20*q.s) (by
      change 1+2+2*q.s+q.s*(1+6+1) ≤ _
      have := q.sp; omega)
  exact ⟨_,hu,eu.only,fun j => by simpa using eu.atIndex j⟩

end Fast.Tab
