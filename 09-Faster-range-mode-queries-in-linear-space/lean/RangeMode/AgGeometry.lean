module

public import RangeMode.AgArchiveBuild
public import RangeMode.AgDenseBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

structure Geometry (a : Band.Params) where
  bucket : Nat
  bp : 0<bucket
  zone : a.w^2*bucket≤a.sim.D

namespace Geometry

variable {a : Band.Params}

def rim (a : Band.Params) : Geometry a := ⟨a.slab,a.grid.bp,a.grid.zone⟩

def strip (a : Band.Params) (j : Nat) (hj : j<a.u) : Geometry a :=
  ⟨a.blockWidth j,(a.strip j hj).bp,(a.strip j hj).zone⟩

def grid (z : Geometry a) : Twin.Grid :=
  ⟨a.screen,a.bins,z.bucket,z.bp,a.eq.symm,rfl,z.zone⟩

theorem rim_grid (a : Band.Params) : (rim a).grid=a.grid := rfl

theorem strip_grid (a : Band.Params) (j : Nat) (hj : j<a.u) :
    (strip a j hj).grid=(a.strip j hj).grid := rfl

def initial (z : Geometry a) (A : List Nat) (r : Bool) :=
  (z.grid.z r).initial (a.common.P A)

theorem D_d (z : Geometry a) : z.grid.D≤a.d := Nat.le_trans z.zone (Nat.le_of_eq a.dim)

theorem D_N (z : Geometry a) : z.grid.D≤a.N := Nat.le_trans z.D_d (dN _)

theorem D_pos (z : Geometry a) : 0<z.grid.D := Nat.mul_pos (Nat.pow_pos a.wp) z.bp

theorem bucket_N (z : Geometry a) : z.bucket≤a.N :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos a.wp)) z.D_N

end Geometry

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {z : ∀ i, Geometry (a i)}

structure SurveyGrid (e : Env I) (a : I → Band.Params) (A : I → List Nat)
    (z : ∀ i, Geometry (a i)) : Prop extends Refs e a A (fun i => (a i).Z) where
  bucket : Know e (fun i => (z i).bucket)

theorem SurveyGrid.pull (h : SurveyGrid e a A z) (hf : Refines e g f) :
    SurveyGrid g (fun i => a (f i)) (fun i => A (f i)) (fun i => z (f i)) :=
  ⟨h.toRefs.pull hf,h.bucket.pull hf⟩

theorem SurveyGrid.D (h : SurveyGrid e a A z) : Know e (fun i => (z i).grid.D) :=
  ((h.w.addr.powNat h.room 2).mul h.bucket.addr h.room).know (h.nat (fun _ => Geometry.D_N _))

theorem SurveyGrid.left (_h : SurveyGrid e a A z) (r : Bool) {x y : I → Nat}
    (hx : Know e x) (hy : Know e y) :
    Know e (fun i => ((z i).grid.z r).left (x i) (y i)) := by
  cases r
  · exact hx
  exact hy

theorem SurveyGrid.right (_h : SurveyGrid e a A z) (r : Bool) {x y : I → Nat}
    (hx : Know e x) (hy : Know e y) :
    Know e (fun i => ((z i).grid.z r).right (x i) (y i)) := by
  cases r
  · exact hy
  exact hx

end RangeMode.AG
