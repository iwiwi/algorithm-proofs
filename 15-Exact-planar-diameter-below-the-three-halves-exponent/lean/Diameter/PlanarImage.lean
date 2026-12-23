module

public import Diameter.FirstExit
public import Diameter.PlanarBatch

@[expose] public section

/-!
# Applying profile bounds to a metric realized on a larger map

Only the distances at the indicated points have to agree. The auxiliary
complete graphs for individual tiny pieces need no planar drawing.
-/

namespace Diameter

open Planar.QCircuit

structure PlanarImage {V : Type} (δ : V → V → Int) where
  X : Type
  D : Type
  F : Type
  A : Layout X D
  face : D → F
  n : Nat
  h : Nat
  f : Nat
  S : A.Sphere face n h f
  G : Graph X
  d : X → X → Int
  metric : Realizes G d
  draw : Drawn G A
  toMap : V → X
  agrees : ∀ x y, δ x y = d (toMap x) (toMap y)

namespace PlanarImage

open Search Search.Memo

variable {V : Type} {δ : V → V → Int} (p : PlanarImage δ)

def reverse : PlanarImage (fun x y => δ y x) :=
  ⟨p.X,p.D,p.F,p.A,p.face,p.n,p.h,p.f,p.S,rev p.G,fun x y => p.d y x,
    p.metric.rev,p.draw.rev p.S.toValid,p.toMap,fun x y => p.agrees y x⟩

theorem batch {fixed n h m k R W : Nat} {g : Network} {qs : List Input}
    {price : Input → Nat → Int} {center : Input → V}
    (a : PlanarData fixed n h m k R W g qs price δ center) :
    PlanarData fixed n h m k R W g qs price p.d (p.toMap ∘ center) := by
  refine ⟨a.indexed,a.shared,a.len,a.seeds,a.short,a.arcs,a.prices,?_⟩
  intro j hj
  obtain ⟨site,c⟩ := a.profile j hj
  refine ⟨p.toMap ∘ site,?_,?_⟩
  · intro i l x b
    simpa only [Profiles.relative,Function.comp_apply,p.agrees] using c.close i l x b
  intro u touch
  obtain ⟨i,m,e⟩ := c.readout _ touch
  exact ⟨i,m,fun x h => by rw [e x h,p.agrees];rfl⟩

open Columns RowTable

variable {a : Library} {b : Ports} {port site : Nat → V} {n R : Nat} {is : List Nat}

theorem model (m : Model a b n δ port site) :
    Model a b n p.d (p.toMap ∘ port) (p.toMap ∘ site) :=
  ⟨m.good,m.normalized,fun i hi j hj => (m.numbers i hi j hj).trans (p.agrees ..)⟩

include p in
theorem count {G : Graph V} (m : Model a b n δ port site)
    (metric : Realizes G δ) (small : Close G b port R)
    (q : Runs.Covers (col a b) b.size (List.range n) is) :
    is.length ≤ (b.size*Profiles.length R+1)^3 := by
  apply q.count (center:=p.toMap ∘ site) (site:=p.toMap ∘ port)
    p.S p.metric.rev (p.draw.rev p.S.toValid)
  · exact fun _ mi _ hj => (p.model m).relative (List.mem_range.mp mi) hj
  exact fun _ mi => m.range metric small (List.mem_range.mp mi)

end PlanarImage
end Diameter
