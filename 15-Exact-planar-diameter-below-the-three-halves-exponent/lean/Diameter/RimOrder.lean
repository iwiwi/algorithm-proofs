module

public import Diameter.CycleOrder

@[expose] public section

/-!
# Ordering the rim of an opened component
-/

namespace Diameter.Opening

open Planar.QCircuit Islands Cycles CycleOrder

variable {X Y F C : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k : Nat} {a : Atlas u} {v : Node u → C} {g : Cell u F → C}
  {p : u.p.F} {o : Origin G}

abbrev Occ (u : Patch G) (p : u.p.F) := {d // u.p.face d = p}

namespace Occ

def prev (d : Occ u p) : Occ u p :=
  ⟨u.p.region.pre d.val,(u.p.region.pre_same d.val).trans d.property⟩

theorem cyclic (u : Patch G) (p : u.p.F) : Cyclic (prev (u:=u) (p:=p)) := by
  intro d e
  rw [along_sub (f:=u.p.region.pre) (fun _ => rfl)]
  exact ((u.p.region.inv.reverse u.p.G.regions).iff ..).mp (d.property.trans e.property.symm)

theorem existsAt (u : Patch G) (p : u.p.F) : Nonempty (Occ u p) := by
  obtain ⟨d,q⟩ := u.p.G.regions.full p
  exact ⟨⟨d,q⟩⟩

def edge (t : Labels a.model (Atlas.region u face) v g) (d : Occ u p) :
    Dart a.model v (tag g p) :=
  ⟨.inr (prev d).val,by
    change tag g p = v (.inr (u.p.A.next (u.p.region.pre d.val)))
    rw [u.p.region.inv.right,on_corner t,d.property]⟩

variable (t : Labels a.model (Atlas.region u face) v g)

theorem edge_next (d : Occ u p) :
    edge t (prev d) = (t.home (tag g p)).next (edge t d) :=
  Subtype.ext (a.prior _).symm

theorem edge_face (d : Occ u p) :
    (t.label (tag g p) (edge t d)).val = .inr p :=
  congrArg Sum.inr (prev d).property

theorem edge_node (d : Occ u p) :
    ((t.home (tag g p)).vertex (edge t d)).val = .inr d.val :=
  congrArg Sum.inr (u.p.region.inv.right _)

theorem edge_inj (d e : Occ u p) (q : edge t d = edge t e) : d = e := by
  have z := congrArg (fun x => ((t.home (tag g p)).vertex x).val) q
  rw [edge_node,edge_node] at z
  exact Subtype.ext (Sum.inr.inj z)

end Occ

structure Rim (u : Patch G) (p : u.p.F) where
  m : Nat
  ix : Index (Occ u p) m
  first : Occ u p
  ordered : Ordered Occ.prev first ix

namespace Rim

def make (u : Patch G) (p : u.p.F) (cap : u.p.h ≤ 2^k) : Meter (Rim u p) :=
  letI := Enumeration.equal u.p.G.faces
  let y := Enumeration.filtered u.p.G.darts (fun d => decide (u.p.face d = p))
    (P:=fun d => u.p.face d = p) (fun _ => decide_eq_true_iff) cap
  have small : y.out.n ≤ u.p.h :=
    Nat.le_trans (Nat.le_of_eq (Enumeration.filtered_size ..)) (u.p.G.darts.bound _)
  have pos : 0 < y.out.n := by
    obtain ⟨z⟩ := Occ.existsAt u p
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (y.out.ix.key z).isLt
  let d := y.out.ix.val ⟨0,pos⟩
  letI := Enumeration.equal u.p.G.darts
  let a := build y.out.ix d (Occ.cyclic u p) (Nat.le_trans small cap)
  ⟨⟨y.out.n,a.out,d,(build_spec ..).1⟩,y.work+a.work+4⟩

variable (r : Rim u p) (t : Labels a.model (Atlas.region u face) v g)

theorem pos : 0 < r.m :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (r.ix.key r.first).isLt

theorem count : r.m = u.p.G.darts.count (fun d => u.p.face d = p) :=
  r.ix.equal (u.p.G.darts.subtype _)

theorem bound : r.m ≤ u.p.h := Nat.le_trans (Nat.le_of_eq r.count) (u.p.G.darts.bound _)

theorem marks (op : u.p.region.hole p) : r.m ≤ u.p.marks := by
  rw [r.count]
  apply Index.mono
  intro d eq
  unfold Planar.QCircuit.Layout.Region.port
  rw [eq]
  exact op

def fee (h k : Nat) := Enumeration.fee h k + CycleOrder.fee h k + 4

theorem cost (u : Patch G) (p : u.p.F) (cap : u.p.h ≤ 2^k) :
    (make u p cap).work ≤ fee u.p.h k := by
  letI := Enumeration.equal u.p.G.darts
  unfold make
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add (Enumeration.filtered_cost ..)
  apply Nat.le_trans (build_spec ..).2
  have b := (make u p cap).out.bound
  unfold CycleOrder.fee
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _)
    (Nat.mul_le_mul_right _ b)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _)

def get (i : Nat) := if h : i < r.m then r.ix.val ⟨i,h⟩ else r.first

theorem number (i : Nat) (q : i < r.m) :
    offset (t.home (tag g p)).next (Occ.edge t r.first) (Occ.edge t (r.get i)) = i := by
  rw [mapped _ _ (Occ.edge_inj t) (Occ.edge_next t) (Occ.cyclic u p),get,dite_eq_left q]
  exact r.ordered.at_index ⟨i,q⟩

def listing : (t.home (tag g p)).Listing (t.label (tag g p)) r.m where
  first := Occ.edge t r.first
  atD i := Occ.edge t (r.get i)
  same i _ := Subtype.ext ((Occ.edge_face t _).trans (Occ.edge_face t _).symm)
  later i j lt top := by rw [r.number t i (by omega),r.number t j top]; exact lt

def rank (i : Port o u p) := code r.ix ⟨i.val,i.property.1⟩

theorem small (i : Port o u p) : r.rank i < r.m :=
  (r.ix.key ⟨i.val,i.property.1⟩).isLt

theorem point (i : Port o u p) : (r.listing t).point (r.rank i) = node t i := by
  apply Subtype.ext
  change ((t.home _).vertex (Occ.edge t (r.get (r.rank i)))).val = _
  rw [Occ.edge_node,get,dite_eq_left (r.small i)]
  exact congrArg (fun x : Occ u p => Sum.inr x.val) (r.ix.left ⟨i.val,i.property.1⟩)

end Rim
end Diameter.Opening
