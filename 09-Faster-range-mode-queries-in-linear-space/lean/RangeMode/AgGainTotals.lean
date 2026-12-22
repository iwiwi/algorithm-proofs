module

public import RangeMode.AgGainScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def gainWork (a : Band.Params) := a.G*a.d*a.Z^7

def gainList (p : Sweep.Test) (j : Nat) : Mem := fun b => (cumulative p j b : Int)

theorem gain_time (a : Band.Params) {d : Nat} (hd : d≤a.d) :
    a.G+(d+total d (fun _ => a.G*a.Z^7+(a.G+a.G)))+1≤5*(gainWork a+1) := by
  have hz := Nat.pow_pos (n:=7) a.zp
  have ht : a.G≤a.G*a.Z^7 := Nat.le_mul_of_pos_right _ hz
  have hm := Nat.mul_le_mul hd ht
  have hu := Nat.mul_le_mul_right (a.G*a.Z^7) hd
  have hi := Nat.le_trans (Nat.le_mul_of_pos_right a.G a.dp) (Nat.le_mul_of_pos_right _ hz)
  have he := Nat.le_mul_of_pos_right d a.gp
  rw [total_const,Nat.mul_add,Nat.mul_add]
  rw [show a.d*(a.G*a.Z^7)=gainWork a by unfold gainWork; ac_rfl] at hm hu
  unfold gainWork at *; omega

variable {I : Type} {e : Env I} {p : I → Sweep.Test} {a : I → Band.Params} {k : I → Nat}

theorem GainRow.next (h : GainRow e a p)
    (hk : Know e k) (hi : ∀ i, k i<(p i).d)
    (hc : Cached e (fun i => (p i).G) (fun i => gainList (p i) (k i))) :
    Writes e (fun i => (p i).G) (fun i => gainList (p i) (k i+1))
      (fun i => (p i).G*(a i).Z^7) (fun i => 6*(p i).G+2) := by
  apply (h.keys hk hi).order h.toScalars h.columns h.gp h.breadth (h.limit hi)
    (b:=fun _ => 0) (fun i => Nat.mul_le_mul_left _ ((a i).power (by decide)))
    (fun _ => scale_by _ (Nat.le_refl _) (Nat.le_refl _))
    (fun i => Nat.le_mul_of_pos_right _ (Nat.pow_pos (a i).zp)) (fun _ => Nat.le_refl _)
  intro J g f hf ho
  apply Writes.mono (Writes.nat (r:=fun i => cumulative (p (f i)) (k (f i)+1))
    (t:=fun i => (a (f i)).Z^2) ho.size _)
    (fun i => Nat.le_trans (scale_by _ (Nat.le_refl _) (Nat.le_refl _))
      (Nat.mul_le_mul_left _ ((a (f i)).power (by decide))))
  constructor
  intro K l m b hm hb hl
  have hu := hf.trans hm
  have hr := (hc.pull hu).at (r:=fun i => cumulative (p (f (m i))) (k (f (m i)))) hb hl
  have ht := (h.pull hu).loss (fun _ => hi _) (ho.pull hm) hb hl
  apply (hr.eval _).add ht
  apply (h.pull hu).square
  intro i
  exact Nat.le_trans (cumulative_limit (p (f (m i))) (k (f (m i))+1) (b i))
    (Nat.le_trans (Nat.mul_le_mul_right _ (hi _)) (h.contract _))

theorem GainRow.totals (h : GainRow e a p) :
    Writes e (fun i => (p i).G) (fun i => gainList (p i) (p i).d)
      (fun i => gainWork (a i)) (fun i => 11*(p i).G) := by
  have hz : Access e (fun i => (p i).G) (fun i => cumulative (p i) 0) (fun _ => 0) :=
    ⟨fun _ _ _ => Know.zero _⟩
  apply Writes.atTime (D:=5) _
    (fun i => show (p i).G+((p i).d+
      total (p i).d (fun _ => (p i).G*(a i).Z^7+((p i).G+(p i).G)))+1≤5*(gainWork (a i)+1) by
        rw [h.widthG]; exact gain_time _ (h.depth i))
  apply Writes.iterate (r:=fun i => gainList (p i))
    (τ:=fun i _ => (p i).G*(a i).Z^7) (b:=fun i => 6*(p i).G+2)
    h.dsize (Writes.constant h.columns hz)
    (fun i => by have := h.gp i; omega)
  intro J g f k hf hk hi hc
  exact (h.pull hf).next hk hi hc

end RangeMode.AG
