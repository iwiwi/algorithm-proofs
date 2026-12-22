module
public import Reach.PortPool

@[expose] public section

/-! An index on a supplied family of maps, and its cold and
incremental construction rules. Handles are fixed for all queries. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports Model
variable {n k i t : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {c : Atlas Z}

structure Index (a : Atlas X) where
  seed : PredV (Label n)
  start : Live (Label n)
  initial : Place n → VertexTree (Place n)
  next : Live (Label n) → Operation (Label n) → Live (Label n)
  inv : Live (Label n) → Prop
  step : Live (Label n) → (Place n → VertexTree (Place n)) →
    Operation (Label n) → Place n → VertexTree (Place n)
  ctrl : Controller (pairEnd n) (places n) (1+4*radius (6*n)) seed start initial next inv step
  state : Live (Label n)
  root : Place n → VertexTree (Place n)
  logbook : Cache
  bank : Cache
  bytes : Nat
  current : Current (pairEnd n) (centerName n) (places n) inv state root a.groups logbook bank bytes
  directory : Directory a.groups bank

def deltaCost (a : Atlas X) (b : Atlas Y) (k : Nat) :=
  ∃ D, OrderedEdit a.groups b.groups D ∧ Budget D k ∧ introducedAll a.groups b.groups ≤ k

theorem marked_enough {D} (o : OrderedEdit a.groups b.groups D)
    (h : Budget D k) (t : affected a.groups b.groups D) : deltaCost a b k :=
  ⟨_,o,h,introduced_count b.disjoint t h⟩

namespace Index
variable (x : Index a)

def age := x.state.additions

def Rebuilt (x : Index a) (time : Nat) :=
  x.age = 0 ∧ time ≤ 6*x.bytes ∧
  ∃ work, Collection (centerName n) x.root EmptyCache a.groups x.logbook x.bank x.bytes work time

def Shift (x : Index a) (y : Index b) (k time : Nat) :=
  x.age + 3*k ≤ radius (6*n) ∧ y.age ≤ x.age+3*k ∧
  (∃ work, Collection (centerName n) y.root x.bank b.groups y.logbook y.bank y.bytes work time) ∧
  x.next = y.next ∧ x.step = y.step ∧
  ∃ i, i ≤ 6*k ∧ Batch (pairEnd n) x.next x.step x.state x.root i y.state y.root

theorem answer (u v) :
    Directory.right a.groups x.bank X u v (x.directory.ask u v) :=
  x.directory.serve a.represents u v

theorem memory (x : Index a) : bound n 1 1 (price*4^3*6) 3 x.bytes := x.current.space

theorem construct (pos : 0 < n) (a : Atlas X) : ∃ x : Index a, ∃ t, x.Rebuilt t := by
  letI : Inhabited (Place n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨s,B,next,inv,step,old,bank,bytes,time,built,h,cur,r,z⟩ :=
    launch a.family (pool_vertices pos) (by simp [places])
  obtain ⟨d⟩ := cur.directory
  exact ⟨⟨_,_,_,_,_,_,h,_,_,_,_,_,cur,d⟩,time,h.none,z,_,r⟩

theorem update (l : deltaCost a b k) (f : x.age + 3*k ≤ radius (6*n)) :
    ∃ y : Index b, ∃ t, x.Shift y k t ∧ bound n 1 2 (k*perPort) 5 t := by
  obtain ⟨D,z,m,h⟩ := l
  obtain ⟨s,B,o,bank,bytes,time,work,cur,r,w,q,t⟩ := x.current.advance x.ctrl
    (fun g => g) (name_inject n) (by simp [places]) b.family z m h f
  obtain ⟨d⟩ := cur.directory
  exact ⟨⟨_,_,_,_,_,_,x.ctrl,_,_,_,_,_,cur,d⟩,time,
    ⟨f,q,⟨_,r⟩,rfl,rfl,t⟩,w⟩

end Index
end Reach.Pairs
