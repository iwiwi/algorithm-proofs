module

public import Diameter.Inherited
public import Diameter.PlanarImage
public import Diameter.TerminalSolver

@[expose] public section

/-!
# An auxiliary graph on genuine vertices of each padded piece

A local edge represents an arbitrary walk of the padded piece. Taking
shortest distances therefore needs no computation on the auxiliary
graph itself. A genuine endpoint may be isolated on genuine edges.
-/

namespace Diameter.Tiny

open Planar.QCircuit Opening Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F}
  {n h f k : Nat} (o : Origin A) (u : Patch A)

def graph := network u.p.A (o.w ∘ u.dart)

def internal : Graph o.Point := fun x y c =>
  ∃ i j : Live o u, Live.place i = x ∧ Live.place j = y ∧ Walk (graph o u) i.val j.val c

def arcs := u.p.G.darts.list.map (fun d =>
  Seeded.Edge.mk (u.p.A.End d) (u.p.A.vertex d) (o.w (u.dart d)))

theorem count : (arcs o u).length = u.p.h := by rw [arcs,List.length_map,Index.length]

theorem relation : Seeded.net (arcs o u) = graph o u := by
  funext x y c
  apply propext
  simp only [Seeded.net,arcs,List.mem_map,Seeded.Edge.mk.injEq,Index.all,true_and]
  rfl

theorem costs (x y c) (e : graph o u x y c) : 0 ≤ c := by
  obtain ⟨d,_,_,rfl⟩ := e
  exact o.pos _

theorem present (i j : Live o u) (c : Int) :
    internal o u (Live.place i) (Live.place j) c ↔ Walk (graph o u) i.val j.val c := by
  constructor
  · rintro ⟨x,y,l,r,p⟩
    rwa [←Live.one _ _ l,←Live.one _ _ r]
  exact fun p => ⟨_,_,rfl,rfl,p⟩

theorem first (i : Live o u) {x : o.Point} {c : Int}
    (p : Walk (internal o u) x (Live.place i) c) :
    ∃ j : Live o u, Live.place j = x ∧ Walk (graph o u) j.val i.val c := by
  suffices ∀ x y c, Walk (internal o u) x y c → ∀ z : Live o u, Live.place z = y →
      ∃ j : Live o u, Live.place j = x ∧ Walk (graph o u) j.val z.val c from
    this _ _ _ p i rfl
  intro x y c q
  induction q with
  | nil => exact fun z eq => ⟨z,eq,.nil _⟩
  | step e _ ih =>
    intro z eq
    obtain ⟨a,b,l,r,d⟩ := e
    obtain ⟨j,m,w⟩ := ih z eq
    obtain rfl := Live.one b j (r.trans m.symm)
    exact ⟨a,l,d.append w⟩

theorem shortest (i j : Live o u) (c : Int) :
    Shortest (internal o u) (Live.place i) (Live.place j) c ↔
    Shortest (graph o u) i.val j.val c := by
  have walk (b : Int) : Walk (internal o u) (Live.place i) (Live.place j) b ↔
      Walk (graph o u) i.val j.val b := by
    refine ⟨fun p => ?_,fun p => .one ((present o u i j _).mpr p)⟩
    obtain ⟨v,e,q⟩ := first o u j p
    rwa [←Live.one v i e]
  simp only [Shortest,walk]

theorem project (x y c) (p : Walk (graph o u) x y c) :
    Walk (network A o.w) (u.point x) (u.point y) c := by
  induction p with
  | nil => exact .nil _
  | step e _ ih =>
    obtain ⟨d,rfl,rfl,rfl⟩ := e
    refine .step ⟨u.dart d,?_,(u.sits.head d).symm,rfl⟩ ih
    rw [Layout.End,Layout.End,u.sits.head,u.sits.rev]

theorem inside (x y c) (p : internal o u x y c) :
    u.inside x.val ∧ u.inside y.val := by
  obtain ⟨i,j,rfl,rfl,_⟩ := p
  exact ⟨Live.inside _,Live.inside _⟩

theorem lift (x y c) (p : internal o u x y c) :
    Walk (network A o.w) x.val y.val c := by
  obtain ⟨i,j,rfl,rfl,h⟩ := p
  exact project o u _ _ _ h

theorem includeArc {x y : o.Point} {c : Int} (p : o.retained u x y c) : internal o u x y c := by
  obtain ⟨d,a,⟨e,rfl⟩,l,r,v⟩ := p
  refine ⟨Live.hit (u.p.A.rev e) (by rw [u.sits.rev,o.flip]; exact a),
    Live.hit e a,Subtype.ext ?_,Subtype.ext ?_,.one ⟨e,rfl,rfl,v⟩⟩
  · change u.point (u.p.A.vertex (u.p.A.rev e)) = _
    rw [u.sits.head,u.sits.rev];exact l
  exact (u.sits.head e).trans r

def table (k : Nat) : Meter (u.p.V → u.p.V → Int) :=
  let es := arcs o u
  let I := u.p.G.vertices
  let a := Slots.store I (fun x => Seeded.toward I es x k)
  ⟨fun x y => Seeded.read I (Slots.atKey I a.out y) x,a.work+5*u.p.h+3⟩

def tableCost (a b k : Nat) := 2+(Seeded.cost a b k+4)*a+5*b+3

theorem table_spec (room : u.p.n+u.p.h < 2^k) :
    let d := table o u k
    Realizes (graph o u) d.out ∧ d.work ≤ tableCost u.p.n u.p.h k := by
  have z (i : u.p.V) := Seeded.toward_spec u.p.G.vertices i (es:=arcs o u)
    (by rw [relation]; exact costs o u)
    (by rw [relation]; exact fun y => reachable u.p.G.toValid _ y i)
    (k:=k) (by rw [count];exact room)
  constructor
  · intro x y
    simp only [table,Slots.load]
    rw [←relation o u];exact (z y).1 x
  have fee := Slots.cost u.p.G.vertices (g:=fun x => Seeded.toward u.p.G.vertices
    (arcs o u) x k) (fun i => (z i).2)
  rw [count] at fee
  exact Nat.add_le_add_right (Nat.add_le_add_right fee _) _

end Diameter.Tiny
