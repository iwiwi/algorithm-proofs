module

public import Diameter.Price.LocalDistances
public import Diameter.Wide

@[expose] public section

/-!
# Facial order and local subgraph certificates
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

variable {s : Table} {r t l : Nat}

theorem port_inside (h : x ∈ (ports u).map u.point) : u.inside x := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨x,rfl⟩

theorem valid (f : Feasible (graph v w) (price I s)) (cap : n ≤ 2^k)
    (room : v.p.n+v.p.h < 2^k) (sub : u.Includes v) :
    Zone.Valid I (graph u w) (data I k w v s).out := by
  refine ⟨fun _ h => point_mem.mpr (port_inside h),List.cons_ne_nil _ _,
    fun x m y z => ?_,fun x m => ?_⟩
  · exact (global_distance f cap room (point_mem.mp m) z).1.lift (subgraph sub)
  exact (global_distance f cap room (port_inside m) m).2 0 (.nil _)

theorem small (I : Index X n) (k : Nat) (w : Y → Int) (s : Table)
    (h : u.p.h ≤ r) (b : u.p.marks+1 ≤ t) (g : u.p.holes+1 ≤ l) :
    Zone.Small (data I k w u s).out r t l := by
  refine ⟨?_,?_,?_,fun _ m => Nat.le_trans (rim_small m) b⟩
  · simp only [data,points,List.length_map,u.p.G.vertices.length]
    exact Nat.le_trans u.p.vertices h
  · simpa only [data,List.length_map,ports_length] using b
  simpa only [data,rims_length] using g

theorem ordered (f : Feasible (graph u w) (price I s)) (cap : n ≤ 2^k)
    (room : u.p.n+u.p.h < 2^k) : Zone.Ordered I (data I k w u s).out := by
  refine ⟨fun _ => rims_cover,?_⟩
  intro xs m
  rcases List.mem_cons.mp m with rfl|h
  · refine ⟨fun _ => u.point (u.p.A.vertex u.s.start),fun i p => ?_,?_⟩
    · simp only [List.length_singleton] at p
      obtain rfl : i = 0 := by omega
      rfl
    intro y _ z _ i j l r h h' h'' b t q
    simp only at q
    omega
  obtain ⟨p,_,rfl⟩ := (batch_mem _).mp h
  let L := listing u p
  refine ⟨fun i => u.point (L.point i),?_,?_⟩
  · rw [rim_order]
    intro i hi
    simp [L]
  intro y my z mz
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp my
  obtain ⟨z,b,rfl⟩ := List.mem_map.mp mz
  obtain ⟨δ,e⟩ := metric_exists f
  have hy := fun i => (distance f cap room (L.point i) m).agree (e _ _)
  have hz := fun i => (distance f cap room (L.point i) b).agree (e _ _)
  have len : (rim u p).out.length = (faceDarts u p).length := by
    rw [rim_order,List.length_ofFn]
  simp only [hy,hz,len]
  exact facial u.p.G e (drawn u.p.G.toValid _) L y z

theorem extension_edge (f : Feasible (graph u w) (price I s)) (cap : n ≤ 2^k)
    (room : u.p.n+u.p.h < 2^k) (e : graph u w x y c) :
    let z := (data I k w u s).out
    x ∈ z.points ∧ y ∈ z.points ∧
      ∀ v ∈ z.ports, Zone.dist I z x v ≤ c + Zone.dist I z y v := by
  obtain ⟨g,h⟩ := inside e
  exact ⟨point_mem.mpr g,point_mem.mpr h,fun v p =>
    (global_distance f cap room g p).2 _ (.step e (global_distance f cap room h p).1)⟩

variable {xs : List (Patch G)} {f : Patch G → Meter Table}

def priced (I : Index X n) (k : Nat) (w : Y → Int) (f : Patch G → Meter Table)
    (v : Patch G) := (f v).next (data I k w v)

def bundle (I : Index X n) (k : Nat) (w : Y → Int) (f : Patch G → Meter Table)
    (xs : List (Patch G)) := Wide.build xs (priced I k w f)

theorem world (q : Carve.Family u xs) (cap : n ≤ 2^k)
    (room : ∀ v ∈ xs, v.p.n+v.p.h < 2^k)
    (ok : ∀ v ∈ xs, Feasible (graph v w) (price I (f v).out)) :
    World I (graph u w) (bundle I k w f xs).out := by
  constructor
  · intro a m
    obtain ⟨v,mv,rfl⟩ := Wide.mem.mp m
    exact valid (ok _ mv) cap (room _ mv) (q.nested _ mv)
  · intro a p b h x g d
    obtain ⟨v,mv,rfl⟩ := Wide.mem.mp p
    obtain ⟨z,mz,rfl⟩ := Wide.mem.mp h
    by_cases e : v = z
    · rw [e];exact .inl rfl
    obtain ⟨j,t⟩ := Carve.meets q.separate mv mz e _ (point_mem.mp g) (point_mem.mp d)
    exact .inr ⟨ports_mem.mpr (.inr j),ports_mem.mpr (.inr t)⟩
  rintro _ _ _ ⟨d,m,rfl,rfl,rfl⟩
  obtain ⟨v,h,t⟩ := q.darts _ m
  exact ⟨_,Wide.mem.mpr ⟨_,h,rfl⟩,extension_edge (ok _ h) cap (room _ h) ⟨d,t,rfl,rfl,rfl⟩⟩

end Diameter.Price
