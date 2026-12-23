module

public import Diameter.GatherRates

@[expose] public section

/-!
# Charging for the last refinement

Local tables can be rebuilt at the last level. This avoids a dictionary
keyed by patch identities. The second construction gets its own charge.
-/

namespace Diameter.Tiny

open Planar.QCircuit Carve Opening

variable {X Y F : Type} {G : Layout X Y} {v root : Patch G} {face : Y → F}
  {n h f k z t R L W : Nat} {o : Origin G} {ht : X → Nat}
  {xs ds : List (Patch G)}

def makePrice (z k : Nat) := tableCost z z k+32*(z+z+1)

theorem small_cost [DecidableEq o.Point] (room : v.p.n+v.p.h < 2^k)
    (size : v.p.h ≤ z) : (make o v k).work ≤ makePrice z k := by
  have := Nat.le_trans v.p.vertices size
  apply Nat.le_trans (time o v room)
  unfold makePrice tableCost Seeded.cost Seeded.fee
  extend_count

variable [DecidableEq o.Point]

theorem fittingRoom (S : G.Sphere face n h f) (room : h+h < 2^k) (u : Patch G) :
    u.p.n+u.p.h < 2^k := by
  have := dart_bound u S.darts
  have := u.p.vertices
  omega

theorem pack_cost (S : G.Sphere face n h f) (room : h+h < 2^k)
    (small : ∀ u ∈ ds, u.p.h ≤ z) :
    (pack o ds k).work ≤ 1+(2+makePrice z k)*ds.length :=
  Wide.cost (fun u m => small_cost (fittingRoom S room u) (small _ m))

theorem size_all (S : G.Sphere face n h f) (room : h+h < 2^k)
    (grade : Graded o W ht) (small : ∀ u ∈ ds, u.p.h ≤ z ∧ u.p.marks+1 ≤ t) :
    ∀ d ∈ (pack o ds k).out, d.Size z t (radius z W) := by
  intro d m
  obtain ⟨u,p,rfl⟩ := member.mp m
  exact sized grade (fittingRoom S room u) (small u p).1 (small u p).2

theorem leaf_cover (S : G.Sphere face n h f) (room : h+h < 2^k)
    (grade : Graded o W ht) (small : ∀ u ∈ ds, u.p.h ≤ z ∧ u.p.marks+1 ≤ t)
    (family : Family v ds) (sub : ds ⊆ xs) :
    LeafCover v (pack o xs k).out (pack o ds k).out z t (radius z W) := by
  refine ⟨?_,size_all S room grade small,?_,?_⟩
  · intro d m
    obtain ⟨u,p,rfl⟩ := member.mp m
    exact member.mpr ⟨_,sub p,rfl⟩
  · intro d m x l
    obtain ⟨u,p,rfl⟩ := member.mp m
    exact (family.nested u p).1 _ ((members ..).mp l)
  intro x p
  obtain ⟨u,m,h⟩ := family.vertices _ p
  exact ⟨_,member.mpr ⟨_,m,rfl⟩,(members ..).mpr h⟩

end Diameter.Tiny
