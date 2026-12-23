module

public import Diameter.LocateCorner

@[expose] public section

namespace Diameter.Opening

open Planar.QCircuit Planar.QPiece Islands

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat} {I : Index X n} {J : Index Y h} {K : Index F f}

theorem inside_count (u : Patch G) (I : Index X n) : I.count u.inside = u.p.n := by
  have h : ∀ x, u.inside x → x ∈ u.p.G.vertices.list.map u.point := by
    rintro _ ⟨v,rfl⟩
    exact List.mem_map.mpr ⟨_,u.p.G.vertices.all _,rfl⟩
  have l := I.cover h
  rw [List.length_map,u.p.G.vertices.length] at l
  have r := u.p.G.vertices.image_bound I (P:=fun _ => True) (Q:=u.inside)
    u.point (fun x _ => ⟨x,rfl⟩) u.sits.vertices
  rw [Index.everything] at r
  exact Nat.le_antisymm l r

theorem vertex_bound (u : Patch G) (I : Index X n) : u.p.n ≤ n :=
  Nat.le_trans (Nat.le_of_eq (inside_count u I).symm) (I.bound _)

theorem dart_bound (u : Patch G) (J : Index Y h) : u.p.h ≤ h := by
  have p := u.p.G.darts.image_bound J (P:=fun _ => True) (Q:=fun _ => True)
    u.dart (fun _ _ => trivial) u.sits.darts
  rwa [Index.everything,Index.everything] at p

def outside (u : Patch G) (I : Index X n) (cap : n ≤ 2^k) :
    Meter (Enumeration (Outside u)) :=
  let t := Injection.inverse u.p.G.vertices I u.point
  let test x := !Injection.present t.out x
  have ok (x : X) : test x ↔ ¬u.inside x := by
    have p := Injection.present_iff
      (Injection.inverse_spec u.sits.vertices u.p.G.vertices I cap).1 x
    change (!Injection.present t.out x) = true ↔ ¬Range u.point x
    rw [←p]; simp [t]
  (Enumeration.filtered I test ok cap).add (t.work+2)

def outerCost (p n k : Nat) := Injection.fee p n k+2+Enumeration.fee n k

theorem outside_cost (u : Patch G) (I : Index X n) (cap : n ≤ 2^k) :
    (outside u I cap).work ≤ outerCost u.p.n n k :=
  Nat.add_le_add (Nat.add_le_add_right
    (Injection.inverse_spec u.sits.vertices u.p.G.vertices I cap).2 _)
    (Enumeration.filtered_cost ..)

def pointIndex (u : Patch G) (I : Index X n) (a : Enumeration (Outside u)) :
    Index (Node u) (n-u.p.n+u.p.h) :=
  (a.ix.sum u.p.G.darts).cast (by
    have eq : a.n = I.count (Layout.Neg u.inside) := a.ix.equal (I.subtype _)
    have := I.opposite u.inside
    rw [inside_count] at this
    omega)

def darts (u : Patch G) (J : Index Y h) : Index (Edge u) (h+u.p.h) := J.sum u.p.G.darts

def faces (u : Patch G) (K : Index F f) : Index (Cell u F) (f+u.p.f) := K.sum u.p.G.faces

theorem euler (u : Patch G) (S : G.Sphere face n h f) :
    2*((n-u.p.n+u.p.h)+(f+u.p.f)) = (h+u.p.h)+4*u.p.f := by
  have := S.euler
  have := u.p.G.euler
  have := vertex_bound u S.vertices
  omega

end Diameter.Opening
