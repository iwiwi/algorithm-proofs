module

public import RangeMode.AgPatternEntry

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def maskCode {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (x y : Nat) :=
  (z.grid.z r).code (a.common.P A) (z.grid.phase (a.common.P A) r x y) x y

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {r : Bool} {x y l : I → Nat}

theorem Directed.code (h : Directed e a A z r)
    (hl : Know e l) (hu : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Eval e (fun i => ((z i).grid.z r).code ((a i).common.P (A i)) (l i) (x i) (y i))
      (fun i => edgeWork (a i) 4) := by
  have hp : Access e (fun i => (a i).w)
      (fun i => ((z i).grid.z r).entry ((a i).common.P (A i)) (l i) (x i) (y i))
      (fun i => edgeWork (a i) 2) :=
    ⟨fun hf hk hv => (h.pull hf).entry (hl.pull hf) (fun _ => hu _) (hx.pull hf)
      (fun _ => hi _) (hy.pull hf) (fun _ => hj _) hk hv⟩
  apply (hp.pack h.room h.w h.patternBase (fun _ _ _ => Sweep.Zone.entry_lt ..)
    (h.nat (fun _ => patterns_N _))).mono
  exact fun _ => edge_step _ (Nat.le_trans (w_Z _) (Nat.le_of_eq (Nat.pow_one _).symm))
    (Nat.le_refl _)

theorem Directed.maskCode (h : Directed e a A z r)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Eval e (fun i => AG.maskCode (z i) (A i) r (x i) (y i))
      (fun i => edgeWork (a i) 9) := by
  apply (h.phase hx hi hy hj).letVal
  intro g hf hl
  exact ((h.pull hf).code hl (fun _ => Geometry.phase_lt ..)
    (hx.pull hf) hi (hy.pull hf) hj).mono (fun _ => edge_mono _ (by decide))

theorem Geometry.mask_lt {a : Band.Params} (z : Geometry a) (A : List Nat)
    (r : Bool) (x y : Nat) : maskCode z A r x y<a.zone.types :=
  Sweep.Zone.code_lt ..

theorem Scalars.patterns (h : Scalars e a) :
    Eval e (fun i => (a i).zone.types) (fun i => (a i).Z) :=
  (h.patternBase.power h.w h.room (fun i => Nat.mul_pos (slots_pos _) (Nat.pow_pos (a i).wp)) (h.nat (fun _ => patterns_N _))).mono
    (fun _ => w_Z _)

end RangeMode.AG
