module

public import Diameter.PaddedSolver

@[expose] public section

/-!
# Bounding the complete padded map

The height bound follows from a unit-length walk to an original
vertex. It applies regardless of the size of the face in which a
particular auxiliary edge was drawn.
-/

namespace Diameter.Analysis

open Planar.QCircuit Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {W n h f B k : Nat} {δ : V → V → Int}

theorem numbers (S : A.Sphere face n h f) : n ≤ h ∧ f ≤ h := by
  constructor
  · have e := S.vertices.cover (P:=fun _ => True) (ys:=S.darts.list.map A.vertex)
      (fun v _ => by
        obtain ⟨d,rfl⟩ := S.stars.full v
        exact List.mem_map.mpr ⟨_,S.darts.all _,rfl⟩)
    rwa [S.vertices.everything,List.length_map,S.darts.length] at e
  have e := S.faces.cover (P:=fun _ => True) (ys:=S.darts.list.map face)
    (fun v _ => by
      obtain ⟨d,rfl⟩ := S.regions.full v
      exact List.mem_map.mpr ⟨_,S.darts.all _,rfl⟩)
  rwa [S.faces.everything,List.length_map,S.darts.length] at e

variable (p : Padded A w W)

def genuineIndex (I : Index V n) : Index p.o.Point n where
  key x := I.key (p.back x)
  val i := p.lift (I.val i)
  left x := by rw [I.left,p.keep.right]
  right i := by rw [p.keep.left,I.right]

theorem included (I : Index V n) : n ≤ p.n := by
  have e := (genuineIndex p I).image_bound p.S.vertices (P:=fun _ => True) (Q:=fun _ => True)
    Subtype.val (fun _ _ => trivial) (fun _ _ h => Subtype.ext h)
  rwa [Index.everything,Index.everything] at e

theorem climbs {x y : p.X} {c : Int} (q : Walk (network p.G (fun _ => 1)) x y c) :
    (p.height x : Int) ≤ p.height y + c := by
  induction q with
  | nil => omega
  | step e _ ih =>
    obtain ⟨d,rfl,rfl,rfl⟩ := e
    have := p.marked.rise d
    dsimp only
    omega

theorem heights (d : D) (x : p.X) : p.height x ≤ p.n := by
  let y := p.lift (A.vertex d)
  obtain ⟨_,q⟩ := reachable p.S.toValid (fun _ => 1) x y.val
  obtain ⟨_,l,h⟩ := q.bounded (M:=1) p.S.vertices (by
    rintro _ _ _ ⟨d,_,_,rfl⟩;exact Int.le_refl _)
  have c := climbs p l
  rw [p.marked.real _ y.property] at c
  omega

end Diameter.Analysis
