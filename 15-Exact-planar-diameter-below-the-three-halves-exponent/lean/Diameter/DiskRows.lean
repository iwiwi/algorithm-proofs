module

public import Diameter.DiskScript

@[expose] public section

/-!
# Persistent rows on a disk with arbitrary boundary copies

No input strings are required. The number of singleton initializations
is at most the square of the number of genuine boundary positions.
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Planar.Credit Rope

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k P W : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}
  {H : X → Nat} (l : Panel r o p k)

def strings (pos : 0 < l.sites.b) (P W : Nat) : Meter (Book × (r.V p → Rope)) :=
  let I := l.sectionAt.vertices.ix
  let J := l.sectionAt.darts.ix
  let L := l.rim.listing r.parts.ok
  let t := SignalForest.solve (r.map p) I J (r.start o) (r.keep o) k
  let e := Probe.make (r.map p) I J (r.edge o) L l.place pos P W k
  let a := l.script t.out e.out
  (RowPlan.solve I a.out t.out.order l.sites.b k).add (t.work+e.work+a.work+8)

def stringCost (n h m b k P W : Nat) :=
  SignalForest.fee n h k+Probe.bill n h m k W+scriptCost n b k+8+
  RowPlan.fee n k (ceiling n P W) (entries b h m k W)

theorem strings_spec (S : G.Sphere face n h f) (grade : Graded o W H)
    (hi : ∀ d, o.w d ≤ (P : Int)) (conn : Reaches o.original)
    (pos : 0 < l.sites.b) (space : 16*(n+h+f+1) < 2^k) :
    let z := l.strings pos P W
    RowPlan.Rows z.out.1 z.out.2 l.values k ∧
    z.out.1.size ≤ RowPlan.cap k (entries l.sites.b l.sectionAt.darts.n l.rim.m k W) ∧
      z.work ≤ stringCost l.sectionAt.vertices.n l.sectionAt.darts.n l.rim.m l.sites.b k P W := by
  let I := l.sectionAt.vertices.ix
  let J := l.sectionAt.darts.ix
  let L := l.rim.listing r.parts.ok
  let U := Gallery.sphere S r l.sectionAt
  let t := SignalForest.solve (r.map p) I J (r.start o) (r.keep o) k
  let e := Probe.make (r.map p) I J (r.edge o) L l.place pos P W k
  have := Gallery.sizes S r l.sectionAt
  have := dart_bound u S.darts
  have := l.rim.bound
  have := l.sites.bound
  obtain ⟨⟨d,tree⟩,w₀⟩ := SignalForest.spec I J
    (r.along o p conn (l.sites.ix.val ⟨0,pos⟩)) (k:=k) (by omega)
  obtain ⟨rows,w₁⟩ := Probe.make_spec U (L:=L) (w:=r.edge o)
    (q:=fun i x => (l.z.query i x).out) (k:=k)
    (fun d => positive o.pos d.val) (edge_bound hi) l.data.shortest
    l.rim.pos (by omega) (by omega) l.place pos (by omega) W
  have valid := l.script_ok S grade hi tree rows
  obtain ⟨ok,num,w₂⟩ := RowPlan.spec I (k:=k) (by omega) valid tree.perm
  exact ⟨ok,num,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add w₀ w₁)
    (l.script_work S t.out e.out)) _) w₂⟩

structure Local (l : Panel r o p k) (B : Book) (x : r.V p → Rope) : Prop where
  sound : B.Sound
  ok : ∀ y, Ok B k (x y)
  room : 2*l.sites.b ≤ 2^k
  left : ∀ y, r.genuine o y → ∀ i : Fin l.sites.b, (x y).val 0 k i.val = l.dist y i
  right : ∀ y, r.genuine o y → ∀ i : Fin l.sites.b, (x y).val 0 k (l.sites.b+i.val) = l.dist y i

theorem localRows {B : Book} {x : r.V p → Rope}
    (q : RowPlan.Rows B x l.values k) (room : 2*l.sites.b ≤ 2^k) : l.Local B x := by
  refine ⟨q.sound,q.ok,room,?_,?_⟩
  · intro y a i
    rw [q.eq _ _ (by omega),Probe.doubled,dite_eq_left i.isLt,values,ite_eq_left a]
  intro y a i
  rw [q.eq _ _ (by omega),Probe.doubled,dite_eq_right (by omega),dite_eq_left (by omega),
    values,ite_eq_left a]
  exact congrArg (l.dist y) (Fin.ext (Nat.add_sub_cancel_left _ _))

end Diameter.Opening.Panel
