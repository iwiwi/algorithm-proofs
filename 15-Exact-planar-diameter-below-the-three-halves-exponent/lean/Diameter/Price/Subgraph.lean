module

public import Diameter.Price.FaceJobs
public import Diameter.Inherited

@[expose] public section

/-!
# Signed subgraphs in global and local numbering
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

def graph (u : Patch G) (w : Y → Int) : Graph X :=
  fun x y c => ∃ d, u.kept d ∧ G.End d = x ∧ G.vertex d = y ∧ w d = c

def inner (u : Patch G) (w : Y → Int) :=
  network u.p.A (fun d => w (u.dart d))

theorem inside (h : graph u w x y c) : u.inside x ∧ u.inside y := by
  obtain ⟨_,⟨d,rfl⟩,rfl,rfl,_⟩ := h
  exact ⟨⟨_,(u.sits.head _).trans (congrArg G.vertex (u.sits.rev d))⟩,u.belongs _⟩

theorem subgraph (s : u.Includes v) : ∀ x y c, graph v w x y c → graph u w x y c := by
  rintro _ _ _ ⟨d,m,rfl,rfl,rfl⟩
  exact ⟨d,s.2 d m,rfl,rfl,rfl⟩

theorem subsafe (s : u.Includes v) (h : Safe (graph u w)) : Safe (graph v w) :=
  fun _ _ q => h _ _ (q.lift (subgraph s))

theorem embedding (u : Patch G) (w : Y → Int) (x y : u.p.V) (c : Int) :
    inner u w x y c ↔ graph u w (u.point x) (u.point y) c := by
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨_,⟨d,rfl⟩,((u.sits.head _).trans
      (congrArg G.vertex (u.sits.rev d))).symm,(u.sits.head d).symm,rfl⟩
  rintro ⟨_,⟨d,rfl⟩,a,b,e⟩
  exact ⟨d,u.sits.vertices _ _ ((u.sits.head _).trans
      ((congrArg G.vertex (u.sits.rev d)).trans a)),
    u.sits.vertices _ _ ((u.sits.head _).trans b),e⟩

theorem path_iff (u : Patch G) (w : Y → Int) (x y : u.p.V) (c : Int) :
    Walk (inner u w) x y c ↔ Walk (graph u w) (u.point x) (u.point y) c :=
  renumber u.sits.vertices (embedding u w) (fun _ _ _ e => (inside e).2)

theorem inner_price {p : X → Int} (h : Feasible (graph u w) p) :
    Feasible (inner u w) (fun x => p (u.point x)) :=
  fun _ _ _ e => h _ _ _ ((embedding ..).mp e)

def points (u : Patch G) := u.p.G.vertices.list.map u.point

theorem point_mem : x ∈ points u ↔ u.inside x := by
  simp [points,Patch.inside,Range,u.p.G.vertices.all]

def rawEdges (u : Patch G) (w : Y → Int) : List (Edge X) :=
  u.p.G.darts.list.map fun d =>
    Edge.mk (G.End (u.dart d)) (G.vertex (u.dart d)) (w (u.dart d))

theorem net_raw (u : Patch G) (w : Y → Int) : net (rawEdges u w) = graph u w := by
  funext x y c
  apply propext
  simp only [net,rawEdges,List.mem_map,Edge.mk.injEq,graph,u.p.G.darts.all,true_and]
  exact ⟨fun ⟨d,h⟩ => ⟨_,⟨d,rfl⟩,h⟩,fun ⟨_,⟨d,rfl⟩,h⟩ => ⟨d,h⟩⟩

def bottom (I : Index X n) (w : Y → Int) (u : Patch G) : Meter Table :=
  (plain I (rawEdges u w) u.p.n).add (4*u.p.h+3)

def bottomFee (k n h : Nat) := 4*h+3+plainFee k n h

theorem bottom_spec (I : Index X n) (cap : n ≤ 2^k) (safe : Safe (graph u w)) :
    let z := bottom I w u
    Feasible (graph u w) (price I z.out) ∧ z.work ≤ bottomFee k u.p.n u.p.h := by
  have cover : Covers (graph u w) (points u) :=
    fun _ _ _ e => ⟨point_mem.mpr (inside e).1,point_mem.mpr (inside e).2⟩
  rw [←net_raw] at safe cover
  obtain ⟨h,c⟩ := plain_spec I cap safe cover (t:=u.p.n)
    (by simp [points,u.p.G.vertices.length])
  rw [net_raw] at h
  rw [show (rawEdges u w).length = _ from (List.length_map _).trans u.p.G.darts.length] at c
  exact ⟨h,Nat.add_le_add_left c _⟩

end Diameter.Price
