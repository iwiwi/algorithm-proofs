module

public import Diameter.ChildMap

@[expose] public section

namespace Diameter.Carve

open Planar.QCircuit Planar.QPiece Decor

variable {X Y : Type} {G : Layout X Y} {u : Patch G} {b : Bool} {k : Nat}
  {c : Choice u.p b} {i : Bool}

namespace Grid

variable (a : Grid u c i)

theorem good : Assemble.Good a.map (flag u c i) := by
  rw [a.same]
  exact ⟨_,_,u.p.region.child u.p.G (c.split.bond i),_,_,_,
    ⟨(sector u c i).subSphere u.p.G⟩,flagged u c i⟩

theorem embed : Embedded G a.map (fun x => u.point x.val) (fun d => u.dart d.val)
    (flag u c i) := by
  rw [a.same]
  exact Embedded.child u (c.split.color i) (c.split.bond i) _ (flagged u c i)

theorem darts_size : a.darts.n = (c.split.piece i).h :=
  a.darts.ix.equal (c.split.piece i).G.darts

theorem size : a.darts.n ≤ u.p.h := Nat.le_trans (Nat.le_of_eq a.darts_size) (c.split.monotone i)

def patch (cap : u.p.h ≤ 2^k) : Meter (Patch G) :=
  Assemble.equip G a.map a.vertices.ix a.darts.ix a.start (fun x => u.point x.val)
    (fun d => u.dart d.val) (flag u c i) a.good a.embed (Nat.le_trans a.size cap)

variable {cap : u.p.h ≤ 2^k}

theorem volume : (a.patch cap).out.p.h = (c.split.piece i).h := a.darts_size

theorem marks : (a.patch cap).out.p.marks = (c.split.piece i).marks := by
  cases a with
  | mk _ _ _ A eq =>
    subst A
    exact Assemble.marks ((sector u c i).subSphere u.p.G)
      (u.p.region.child u.p.G (c.split.bond i)) (flagged u c i)

theorem holes : (a.patch cap).out.p.holes ≤ (c.split.piece i).holes := by
  cases a with
  | mk _ _ _ A eq =>
    subst A
    exact Assemble.holes ((sector u c i).subSphere u.p.G)
      (u.p.region.child u.p.G (c.split.bond i)) (flagged u c i)

theorem fee : (a.patch cap).work ≤ Assemble.cost a.darts.n k := Assemble.bill

theorem inside : u.Includes (a.patch cap).out := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  rintro _ ⟨d,rfl⟩
  exact ⟨d.val,rfl⟩

theorem contains {d : u.p.D} (own : u.p.region.owns (c.split.color i) d) :
    (a.patch cap).out.kept (u.dart d) :=
  ⟨(⟨d,Or.inl own⟩ : (sector u c i).Dart),rfl⟩

theorem ports (d : (sector u c i).Dart) :
    (a.patch cap).out.p.region.port d ↔ u.p.region.port d.val ∨
      ¬u.p.region.owns (c.split.color i) d.val := by
  refine ((a.patch cap).out.s.marked d).symm.trans ?_
  have p : (a.patch cap).out.s.port d = flag u c i d :=
    Assemble.flag (I:=a.vertices.ix) (J:=a.darts.ix) (start:=a.start)
      (inc:=a.embed) (ok:=a.good) (cap:=Nat.le_trans a.size cap) d
  exact (iff_of_eq (congrArg (· = true) p)).trans
    ((flagged u c i d).trans (u.p.region.child_port u.p.G (c.split.bond i) d))

end Grid

variable (u : Patch G) (c : Choice u.p b) (i : Bool)

def child (cap : u.p.h ≤ 2^k) : Meter (Patch G) :=
  let a := grid u c i cap
  (a.out.patch cap).add (a.work+2)

noncomputable def cost (p : Piece) {b : Bool} (c : Choice p b) (i : Bool) (k : Nat) :=
  gridCost p.n p.h k+2+Assemble.cost (c.split.piece i).h k

theorem child_cost (cap : u.p.h ≤ 2^k) : (child u c i cap).work ≤ cost u.p c i k := by
  have t := (grid u c i cap).out.fee (cap:=cap)
  rw [(grid u c i cap).out.darts_size] at t
  exact Nat.add_le_add (Nat.add_le_add_right (bill u c i cap) _) t

def Children (u : Patch G) (p q : Patch G) :=
  u.Includes p ∧ u.Includes q ∧
  (∀ d, u.kept d → p.kept d ∨ q.kept d) ∧
  (∀ x, u.inside x → p.inside x ∨ q.inside x)

theorem both (a : Grid u c false) (t : Grid u c true) (cap : u.p.h ≤ 2^k) :
    Children u (a.patch cap).out (t.patch cap).out := by
  have arcs : ∀ d, u.kept d →
      (a.patch cap).out.kept d ∨ (t.patch cap).out.kept d := by
    rintro _ ⟨d,rfl⟩
    by_cases own : u.p.region.owns c.split.P d
    · exact .inl (a.contains (cap:=cap) (d:=d) own)
    exact .inr (t.contains (cap:=cap) (d:=d) own)
  refine ⟨a.inside,t.inside,arcs,?_⟩
  intro x hit
  obtain ⟨d,k,rfl⟩ := u.surrounds x hit
  rcases arcs d k with ⟨d,rfl⟩|⟨d,rfl⟩
  · exact .inl ((a.patch cap).out.belongs d)
  exact .inr ((t.patch cap).out.belongs d)

theorem cover (cap : u.p.h ≤ 2^k) :
    Children u (child u c false cap).out (child u c true cap).out :=
  both u c (grid u c false cap).out (grid u c true cap).out cap

end Diameter.Carve
