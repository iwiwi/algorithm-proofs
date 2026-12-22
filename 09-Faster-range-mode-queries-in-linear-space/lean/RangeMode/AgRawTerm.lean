module

public import RangeMode.AgGameRun

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Deep

def floorChoice (a : Band.Params) := startMod (2*a.bins.t)

theorem floor_twice (a : Band.Params) : 2*floorChoice a=a.bins.base := by
  have ht : 0<a.bins.t := Nat.pow_pos (by decide)
  rw [floorChoice,startMod,←Nat.pow_succ',show (2*a.bins.t-1).succ=2*a.bins.t by omega]
  rfl

theorem base_limit (a : Band.Params) : a.bins.base≤a.N := by
  rw [bin_base]; exact powerN _ (by decide)

theorem floor_size (a : Band.Params) : floorChoice a≤a.Z^6 := by
  have ht := floor_twice a
  rw [bin_base] at ht
  exact Nat.le_trans (by omega : _ ≤a.Z^2) (a.power (by decide))

theorem extra_group (a : Band.Params) : (a.bins.groups+1)*a.bins.width≤a.N^2 := by
  have hq : 2≤a.Q :=
    Nat.le_trans (twoZ _) (Nat.le_trans a.zB a.BQ)
  have hu : a.bins.groups+1≤a.N := by
    have ht := Nat.mul_le_mul_right a.B hq
    rw [a.QB] at ht
    have : a.bins.groups≤a.B := a.bins.count_le
    have := a.bp; omega
  rw [Nat.pow_two]
  exact Nat.mul_le_mul hu (Nat.le_trans (Nat.le_of_lt (bin_width a)) (ZN a))

theorem term_bound (a : Band.Params) (x : Tint.Raw) (j d : Nat) :
    Deep.weight a.bins.width (a.bins.part (x.falseAt (floorChoice a+d)) j)≤a.Z^4 :=
  Nat.le_trans (Subset.weight_bound ..) (Nat.le_trans (Nat.le_of_lt (bin_width _))
    (Nat.le_trans (oneZ _) (a.power (by decide))))

variable {I : Type} {e : Env I} {a : I → Band.Params} {x : I → Tint.Raw} {j k d : I → Nat}

theorem Scalars.floorChoice (h : Scalars e a) : Know e (fun i => AG.floorChoice (a i)) := by
  apply (h.binBase.div h.room.two).congr
  intro i; rw [←floor_twice,Nat.mul_div_cancel_left _ (by decide)]

theorem Scalars.floorAdd (h : Scalars e a) (hd : Know e d) (hu : ∀ i, d i<AG.floorChoice (a i)) :
    Know e (fun i => AG.floorChoice (a i)+d i) :=
  h.floorChoice.add hd (h.nat (fun i => by
    have := hu i; have := floor_twice (a i); have := base_limit (a i); omega))

theorem Scalars.inBin (h : Scalars e a) (hj : Know e j) (hu : ∀ i, j i≤(a i).bins.groups)
    (hk : Know e k) (hw : ∀ i, k i<(a i).bins.width) :
    Know e (fun i => j i*(a i).bins.width+k i) := by
  have he i := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hu i))) (extra_group _)
  have hz i : j i*(a i).bins.width+k i≤(a i).N^2 := by
    have ht := he i; rw [Nat.succ_mul] at ht
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt (hw i)) _) ht
  exact (hj.mul h.binWidth (h.square (fun i => Nat.le_trans (Nat.le_add_right ..) (hz i)))).add
    hk (h.square hz)

theorem RawData.term (h : RawData e a x) (hj : Know e j) (hu : ∀ i, j i≤(a i).bins.groups)
    (hd : Know e d) (hw : ∀ i, d i<floorChoice (a i)) :
    Eval e (fun i => Deep.weight (a i).bins.width
      ((a i).bins.part ((x i).falseAt (floorChoice (a i)+d i)) (j i)))
      (fun i => (a i).Z^24) := by
  have hm := h.left.floorAdd hd hw
  have ht : Scans e a (fun i => (a i).bins.width)
      (fun i => (a i).bins.part ((x i).falseAt (floorChoice (a i)+d i)) (j i)) 1 := by
    constructor
    intro J g f k hf hk hl
    have u := h.pull hf
    exact (u.spurious (u.left.inBin (hj.pull hf) (fun _ => hu _) hk hl)
      (hm.pull hf)).atTime _
  exact (ht.count h.left.toScalars (fun _ => Nat.le_of_lt (bin_width _))
    h.left.binWidth (fun _ => Nat.le_refl _)).raiseZ (by decide)

end RangeMode.AG
