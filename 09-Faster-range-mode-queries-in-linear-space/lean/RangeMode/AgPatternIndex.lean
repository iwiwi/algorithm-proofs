module

public import RangeMode.AgDeskSeed

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Digits

def patternIndex {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (x y : Nat) :=
  Digits.pair a.zone.types (z.grid.phase (a.common.P A) r x y) (maskCode z A r x y)

def patternCount (a : Band.Params) := a.screen.delay*a.zone.types

theorem pattern_count (a : Band.Params) : patternCount a≤a.Z^20 := by
  rw [Nat.pow_succ' (n:=19)]; exact Nat.mul_le_mul a.delay_le a.patterns

theorem pattern_lt {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (x y : Nat) :
    patternIndex z A r x y<patternCount a :=
  pair_lt (Geometry.phase_lt ..) (Geometry.mask_lt ..)

theorem pattern_address (a : Band.Params) : patternCount a*a.screen.contexts<lim a :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))) (first_index a)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {x y j : I → Nat}

theorem IndexedGrid.pattern (h : IndexedGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Eval e (fun i => patternIndex (z i) (A i) r (x i) (y i)) (fun i => edgeWork (a i) 9) := by
  have p := h.side r
  apply (p.phase hx hi hy hj).afterPair (p.maskCode hx hi hy hj)
  intro g hf hl hc
  exact (hl.addr.pair hc.addr (h.kinds.pull hf).addr (h.room.pull hf)).know
    ((h.toScalars.pull hf).nat (fun i => Nat.le_trans (Nat.le_of_lt (pattern_lt ..))
      (Nat.le_trans (pattern_count _) (powerN _ (by decide)))))

theorem Geometry.desk_eq {a : Band.Params} (z : Geometry a) (A : List Nat)
    (r : Bool) (x y j : Nat) :
    Digits.pair a.screen.contexts
      (patternIndex z A r ((z.grid.z r).left x y) ((z.grid.z r).right x y))
      (paneCode a A (!r) x y j) = z.grid.address (a.common.P A) r x y j := by
  cases r <;> rfl

theorem IndexedGrid.address (h : IndexedGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G)
    (hj : Know e j) :
    Eval e (fun i => (z i).grid.address ((a i).common.P (A i)) r (x i) (y i) (j i))
      (fun i => edgeWork (a i) 21) := by
  have hp := h.pattern r (h.left r hx hy) (fun i => (z i).left_lt r (hi _) (hl _))
    (h.right r hx hy) (fun i => (z i).right_lt r (hi _) (hl _))
  apply (hp.mono (fun _ => edge_mono _ (by decide))).afterPair
    ((h.paneCode (!r) hx hi hy hl hj).mono (fun _ => edge_mono _ (by decide)))
  intro g hf ht hu
  have he := ht.addr.pair hu.addr (h.contexts.pull hf) (h.room.pull hf)
  apply (he.know _).congr (fun _ => Geometry.desk_eq ..)
  apply (h.toScalars.pull hf).word
  exact fun i => Nat.lt_trans (pair_lt (pattern_lt ..) (paneCode_lt _ _ _ (hi i) (hl i)))
    (pattern_address _)

end RangeMode.AG
