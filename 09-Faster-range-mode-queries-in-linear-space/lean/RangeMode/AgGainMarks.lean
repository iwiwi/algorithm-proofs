module

public import RangeMode.AgGainTotals

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def niceWork (a : Band.Params) := a.G*a.d*a.Z^9

theorem gain_nice (a : Band.Params) : gainWork a≤niceWork a :=
  Nat.mul_le_mul_left _ (a.power (by decide))

theorem G_nice (a : Band.Params) : a.G≤niceWork a := Nat.le_trans
  (Nat.le_mul_of_pos_right a.G a.dp) (Nat.le_mul_of_pos_right _ (Nat.pow_pos a.zp))

theorem gain_math (a : Band.Params) (p : Sweep.Test) (b : Nat) (hp : p.T≤a.N^2) :
    p.m*p.m≤a.N^4 ∧ 4*p.T*p.lost b≤a.N^5 := by
  have hm := Nat.le_trans p.max_m hp
  have hl := Nat.le_trans (p.losses b) hp
  refine ⟨Nat.le_trans (Nat.mul_le_mul hm hm) (Nat.le_of_eq (Nat.pow_add a.N 2 2).symm),?_⟩
  rw [Nat.mul_assoc,Nat.pow_succ' (n:=4),show a.N^4=a.N^2*a.N^2 from Nat.pow_add a.N 2 2]
  exact Nat.mul_le_mul (Nat.le_trans (by decide) (N16 a)) (Nat.mul_le_mul hp hl)

variable {I : Type} {e : Env I} {p : I → Sweep.Test} {a : I → Band.Params} {b : I → Nat}

theorem GainRow.mass (h : GainRow e a p) :
    Eval e (fun i => (p i).m) (fun i => niceWork (a i)) := by
  have hw := h.nat (x:=fun i => (p i).d) (fun i => Nat.le_trans (h.depth _) (dN _))
  have ha : Access e (fun i => (p i).G) (fun i j => Deep.weight (p i).d ((p i).x j))
      (fun i => steps (p i).d ((a i).Z^6)) := by
    constructor
    intro J g f j hf hj hl
    exact countBits (b:=fun i => (p (f i)).x (j i)) (h.room.pull hf) (h.dsize.pull hf)
      (hw.pull hf) (fun hm hk hi => (h.column (hf.trans hm) hk hi (hj.pull hm) (fun _ => hl _)).1)
  apply (ha.sum h.room h.columns
    (h.square (fun i => Nat.le_trans (p i).max_m (h.bound _)))).mono
  intro i
  rw [niceWork,←h.widthG i,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hp := scale_by (a i) (h.depth i) (Nat.le_refl ((a i).Z^6))
  rw [show 6+1=7 from rfl] at hp
  have hh := Nat.mul_pos (a i).dp (Nat.pow_pos (n:=7) (a i).zp)
  have ht := Nat.mul_le_mul_left ((a i).d*(a i).Z^7) (twoZ (a i))
  have hs := Nat.mul_le_mul_left (a i).d ((a i).power (by decide : 8≤9))
  rw [Nat.pow_succ _ 7,←Nat.mul_assoc] at hs
  omega

theorem GainRow.total (h : GainRow e a p) :
    Eval e (fun i => (p i).T) (fun i => niceWork (a i)) := by
  apply (h.dsize.eval _).mul
    ((h.eligible.weight h.room h.columns (h.nat h.breadth)).mono
      (fun i => by rw [h.widthG]; exact G_nice _))
  exact h.square h.bound

theorem GainRow.mark (h : GainRow e a p)
    (hm : Know e (fun i => (p i).m)) (ht : Know e (fun i => (p i).T))
    (hc : Cached e (fun i => (p i).G) (fun i => gainList (p i) (p i).d))
    (hb : Know e b) (hi : ∀ i, b i<(p i).G) : Flag e (fun i => (p i).nice (b i)) := by
  have hu := hc.at (r:=fun i => cumulative (p i) (p i).d) hb hi
  have hl := hu.congr (fun i => cumulative_eq (p i) (b i))
  have hp i := gain_math (a i) (p i) (b i) (h.bound _)
  have hx := (hm.mul hm (h.boundN (by decide) (fun i => (hp i).1))).congr
    (fun _ => (Nat.pow_two _).symm)
  have hy := (((h.lit 4 (by decide)).addr.mul ht.addr h.room).mul hl.addr h.room).know
    (h.boundN (by decide) (fun i => (hp i).2))
  exact (h.eligible.get (Refines.refl _) hb hi).and (Flag.le h.room hx hy)

def niceTape (p : Sweep.Test) : Mem := fun b => (bit (p.nice b) : Int)

theorem GainRow.write (h : GainRow e a p) :
    Writes e (fun i => (p i).G) (fun i => niceTape (p i)) (fun i => niceWork (a i))
      (fun i => 11*(p i).G) := by
  have hu i : (p i).G≤niceWork (a i) := by rw [h.widthG]; exact G_nice _
  apply (h.totals.mono (u:=fun i => niceWork (a i)) (fun _ => gain_nice _)).usingTable
    (b:=fun _ => 0) (fun _ => Nat.le_refl _)
    (fun i => by have := h.gp i; omega) hu hu
  intro J g f hf hc
  apply Writes.pin (h.mass.pull hf)
  intro K l m hm hx
  apply Writes.pin (h.total.pull (hf.trans hm))
  intro R d n hn hy
  have hv := (hf.trans hm).trans hn
  apply Writes.mono (Writes.constant (r:=fun i j => bit ((p (f (m (n i)))).nice j))
    (h.columns.pull hv) _) (fun _ => hu _)
  constructor
  intro S w u j hj hb hl
  exact (h.pull (hv.trans hj)).mark (hx.pull (hn.trans hj)) (hy.pull hj)
    (hc.pull ((hm.trans hn).trans hj)) hb hl

end RangeMode.AG
