module

public import RangeMode.AgMeetWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet

theorem bin_levels (a : Band.Params) : 5*a.bins.r+1≤a.Z := by
  have := Sweep.Params.eight a.big
  rw [←a.eq] at this
  change 5*a.r+1≤a.Z
  have := a.big; have := a.tiny; omega

variable {I : Type} {e : Env I} {a : I → Band.Params}
  {l : I → Items} {S : I → Deep.Mask} {X : I → Tape}

theorem Scalars.binLevels (h : Scalars e a) : Know e (fun i => 5*(a i).bins.r+1) :=
  h.bins.stats.rad.know (h.nat (fun _ => Nat.le_trans (bin_levels _) (ZN _)))

theorem ItemData.write (h : ItemData e a l) :
    Writes e (fun i => (a i).bins.words) (fun i => (a i).bins.write (l i))
      (fun i => (a i).Z^35) (fun i => (a i).Z^19) := by
  refine (Writes.single h.room (h.level.raiseZ (by decide))).join ?_
  refine (Writes.times (t:=fun i => (a i).Z^34) h.binLevels
    (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro J g f j hf hj _
    have v := h.pull hf
    refine (Writes.times (t:=fun i => (a (f i)).Z^28) v.binSeeds
      (fun _ => Zpower_pos ..) ?_).mono ?_
    · intro K r w s hw hs hu
      have hh := hf.trans hw
      have z : Seeded r (fun i => a (f (w i)))
          (fun i => (a (f (w i))).bins.index (j (w i))) s :=
        ⟨(h.pull hh).indexShape (hj.pull hw),hs,hu⟩
      exact (z.write (h.pull hh)).resize (fun _ => by rw [Atlas.row,Band.Params.binsZ])
    exact fun _ => Zpower_le _ (Nat.le_of_eq (binSeeds _)) (Nat.le_refl _)
  intro i
  exact Zpower_le _ (Nat.le_trans (bin_levels _) (oneZ _)) (Nat.le_refl _)

theorem BinInput.store (h : BinInput e a S X) :
    Writes e (fun i => (a i).bins.size) (fun i => (a i).bins.store (S i) (X i))
      (fun i => (a i).B*(a i).Z^35) (fun i => (a i).Z^19) := by
  unfold Bundle.store Bundle.record Bundle.size
  refine (Writes.times (t:=fun i => (a i).Z^35) h.bins.groups
    (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro J g f j hf hj hi
    exact ((h.pull hf).items hj hi).write
  exact fun i => Nat.mul_le_mul_right _ (a i).bins.count_le

end RangeMode.AG
