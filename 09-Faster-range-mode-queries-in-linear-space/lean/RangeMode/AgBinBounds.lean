module

public import RangeMode.AgScanMask

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe Digits

theorem bin_width (a : Band.Params) : a.bins.width<a.Z := by
  rw [←a.binsZ]
  have ht : 8*a.bins.r≤a.bins.t := (a.bins.index 0).tall
  change (2^a.bins.r)^5<2^a.bins.t
  rw [←Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by have := a.bins.large; omega)

theorem width_positive (a : Band.Params) : 0<a.bins.width := Nat.pow_pos (Nat.pow_pos (by decide))

theorem bin_base (a : Band.Params) : a.bins.base=a.Z^2 := by
  rw [←a.binsZ,Bundle.base,Atlas.Z,Nat.mul_comm 2,Nat.pow_mul]

theorem bin_bits (a : Band.Params) : 2^a.bins.b=a.Z^3 := by
  rw [←a.binsZ,Atlas.b,Atlas.Z,Nat.mul_comm 3,Nat.pow_mul]

theorem bin_token (a : Band.Params) (S : Deep.Mask) (X : Tape) (g j : Nat) :
    (a.bins.bins S X g).token j<a.Z^3 := by
  have hs := Subset.nth_le a.bins.width (a.bins.part S g) j
  have ht : a.bins.slot S g j<a.Z := Nat.lt_of_le_of_lt hs (bin_width _)
  have hu := pair_lt ht (Nat.mod_lt (X (a.bins.place S g j)) a.bins.base_pos)
  rw [show a.Z^3=a.Z*a.bins.base by rw [bin_base,Nat.pow_succ' (n:=2)]]
  exact hu

theorem bin_block {a : Band.Params} {i : Nat} (hi : i<a.bins.groups) :
    i*a.bins.width+a.bins.width≤a.bins.span := by
  rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi

theorem place_span {a : Band.Params} {i : Nat} (hi : i<a.bins.groups)
    (S : Deep.Mask) (j : Nat) : a.bins.place S i j≤a.bins.span :=
  Nat.le_trans (Nat.add_le_add_left (Subset.nth_le ..) _) (bin_block hi)

variable {I : Type} {e : Env I} {a : I → Band.Params} {i : I → Nat}

theorem Scalars.Zpow (h : Scalars e a) (k : Nat) (hk : k≤1024) :
    Know e (fun i => (a i).Z^k) :=
  (h.Z.addr.powNat h.room k).know (h.nat (fun _ => powerN _ hk))

theorem Scalars.binWidth (h : Scalars e a) : Know e (fun i => (a i).bins.width) :=
  ((h.bins.stats.t).addr.powNat h.room 5).know
    (h.nat (fun i => Nat.le_trans (Nat.le_of_lt (bin_width (a i))) (ZN _)))

theorem Scalars.binBase (h : Scalars e a) : Know e (fun i => (a i).bins.base) :=
  (h.Zpow 2 (by decide)).congr (fun _ => (bin_base _).symm)

theorem Scalars.binStart (h : Scalars e a) (hi : Know e i) (hu : ∀ j, i j<(a j).bins.groups) :
    Know e (fun j => i j*(a j).bins.width) :=
  hi.mul h.binWidth (h.word (fun j => Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right ..) (bin_block (hu j))) (bin_span _)))

end RangeMode.AG
