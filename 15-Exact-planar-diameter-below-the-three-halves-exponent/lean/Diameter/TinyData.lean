module

public import Diameter.ShortPiece

@[expose] public section

/-!
# Data of a tiny patch on the original point set

Only local searches use the patch's private vertex numbers. At its
public interface an endpoint can be located by a scan of the small list.
The list of terminals can contain repeated occurrences.
-/

namespace Diameter.Tiny

open Planar.QCircuit Opening

structure Data (V : Type) where
  points : List V
  ports : List V
  get : V → V → Meter Int

instance {V : Type} : Inhabited (Data V) := ⟨⟨[],[],fun _ _ => ⟨0,1⟩⟩⟩

variable {X Y : Type} {A : Layout X Y} {z W k : Nat} {ht : X → Nat}
  (o : Origin A) (u : Patch A)

def original (x : u.p.V) : Option (Live o u) :=
  if h : o.point (u.point x) then some ⟨x,h⟩ else none

def vertices := u.p.G.vertices.list.filterMap (original o u)

theorem all (x : Live o u) : x ∈ vertices o u := by
  apply List.mem_filterMap.mpr
  exact ⟨x.val,u.p.G.vertices.all _,by rw [original,dite_eq_left x.property]⟩

theorem howMany : (vertices o u).length ≤ u.p.n := by
  exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq u.p.G.vertices.length)

def boundary (d : u.p.D) : Option o.Point :=
  if e : o.point (A.vertex (u.dart d)) then some ⟨_,e⟩ else none

def marks := (u.p.G.darts.list.filter u.s.port).filterMap (boundary o u)

theorem marked (x : o.Point) : x ∈ marks o u ↔ u.marked x.val := by
  constructor
  · intro m
    obtain ⟨d,e,p⟩ := List.mem_filterMap.mp m
    refine ⟨d,(u.s.marked d).mp (List.mem_filter.mp e).2,?_⟩
    rw [boundary] at p
    split at p
    · obtain rfl := Option.some.inj p
      rfl
    contradiction
  rintro ⟨d,b,e⟩
  refine List.mem_filterMap.mpr ⟨d,List.mem_filter.mpr
    ⟨u.p.G.darts.all _,(u.s.marked d).mpr b⟩,?_⟩
  have h : o.point (A.vertex (u.dart d)) := e.symm ▸ x.property
  rw [boundary,dite_eq_left h]
  exact congrArg some (Subtype.ext e)

def ports := marks o u ++ ((vertices o u).take 1).map Live.place

theorem portCount : (ports o u).length ≤ u.p.marks+1 := by
  have t : (marks o u).length ≤ u.load.out := List.length_filterMap_le ..
  rw [u.measure] at t
  rw [ports,List.length_append,List.length_map,List.length_take]
  omega

theorem portInside (x : o.Point) (m : x ∈ ports o u) : u.inside x.val := by
  rcases List.mem_append.mp m with a|a
  · obtain ⟨d,_,p⟩ := (marked o u x).mp a
    exact p ▸ u.belongs d
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp a
  exact Live.inside _

theorem portExists (x : o.Point) (a : u.inside x.val) : ports o u ≠ [] := by
  obtain ⟨v,_⟩ := Live.full _ a
  have e := List.ne_nil_of_mem (all o u v)
  unfold ports
  cases p : vertices o u with
  | nil => contradiction
  | cons => simp

variable [DecidableEq o.Point]

def find (vs : List (Live o u)) (x : o.Point) :=
  vs.find? (fun v => decide (Live.place v = x))

theorem finds (i : Live o u) : find o u (vertices o u) (Live.place i) = some i := by
  unfold find
  cases e : (vertices o u).find? _ with
  | none =>
    have t := (List.find?_eq_none.mp e) i (all o u i)
    simp at t
  | some y =>
    have h := List.find?_some e
    exact congrArg some (Live.one _ _ (of_decide_eq_true h))

def access (vs : List (Live o u)) (d : u.p.V → u.p.V → Int)
    (x y : o.Point) : Meter Int :=
  ⟨match find o u vs x, find o u vs y with
   | some i,some j => d i.val j.val
   | _,_ => 0, 8+12*vs.length⟩

def make (k : Nat) : Meter (Data o.Point) :=
  let vs := vertices o u
  let t := table o u k
  ⟨⟨vs.map Live.place,marks o u ++ (vs.take 1).map Live.place,access o u vs t.out⟩,
    t.work+32*(u.p.h+u.p.n+1)⟩

theorem members (x : o.Point) : x ∈ (make o u k).out.points ↔ u.inside x.val := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Live.inside _
  intro h
  obtain ⟨i,rfl⟩ := Live.full _ h
  exact List.mem_map.mpr ⟨_,all o u i,rfl⟩

theorem computed (room : u.p.n+u.p.h < 2^k) {x y : o.Point} (a : u.inside x.val)
    (b : u.inside y.val) :
    Shortest (internal o u) x y ((make o u k).out.get x y).out := by
  obtain ⟨i,rfl⟩ := Live.full _ a
  obtain ⟨j,rfl⟩ := Live.full _ b
  simp only [make,access,finds]
  exact (shortest o u i j _).mpr ((table_spec o u room).1 _ _)

theorem time (room : u.p.n+u.p.h < 2^k) :
    (make o u k).work ≤ tableCost u.p.n u.p.h k+32*(u.p.h+u.p.n+1) :=
  Nat.add_le_add_right (table_spec o u room).2 _

end Diameter.Tiny
