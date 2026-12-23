module

public import Diameter.Assemble

@[expose] public section

namespace Diameter

open Planar.QCircuit Planar.QPiece Layout Cycles

namespace Enumeration

variable {V D : Type} {n h k : Nat} {S : D → Prop}

def image (I : Index V n) (J : Index D h) (f : D → V) (test : D → Bool) :
    Meter (V → Bool) :=
  let xs := (J.list.filter test).map f
  let t := Masks.mark (code I) xs
  let a := Slots.store I (fun x => t.out.key (code I x))
  ⟨Slots.atKey I a.out,5*h+3+t.work+a.work⟩

def imageCost (n h k : Nat) := 5*h+3+(1+h*(k+2))+(2+(k+1+4)*n)

theorem image_spec (I : Index V n) (J : Index D h) (f : D → V) (test : D → Bool)
    (ok : ∀ d, test d ↔ S d) (cap : n ≤ 2^k) :
    let u := image I J f test
    (∀ x, u.out x ↔ ∃ d, S d ∧ f d = x) ∧ u.work ≤ imageCost n h k := by
  let xs := (J.list.filter test).map f
  let t := Masks.mark (code I) xs
  constructor
  · intro x
    simp only [image,Slots.load]
    change Masks.bit (code I) xs x ↔ _
    simp [Masks.bit_iff (codes I cap),xs,ok,J.all]
  have bound : xs.length ≤ h := by
    rw [show xs.length = (J.list.filter test).length from List.length_map f]
    simpa only [J.length] using List.length_filter_le test J.list
  have mt := Nat.le_trans (Masks.mark_fee (codes I cap) xs)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)
  have st := Slots.cost I (fun x => t.out.key_cost ((codes I cap).size x))
  exact Nat.add_le_add (Nat.add_le_add_left mt _) st

end Enumeration

namespace Carve

open Decor

variable {X Y : Type} {G : Layout X Y} (u : Patch G) {b : Bool} {k : Nat}
  (c : Choice u.p b) (i : Bool)

noncomputable abbrev sector := u.p.region.side (c.split.bond i)

def owns (d : u.p.D) := c.test (u.s.assign d) != i

theorem owned (d : u.p.D) : owns u c i d ↔ u.p.region.owns (c.split.color i) d := by
  cases i <;> simp [owns,u.s.assign_eq,Layout.Region.owns,Piece.Split.color,Layout.Neg,←c.right]

def keep (d : u.p.D) := owns u c i d || owns u c i (u.p.A.rev d)

theorem kept (d : u.p.D) : keep u c i d ↔ (sector u c i).keep d := by
  rw [keep,Bool.or_eq_true,owned,owned]
  rfl

def flag (d : (sector u c i).Dart) := u.s.port d.val || !owns u c i d.val

theorem flagged (d : (sector u c i).Dart) : flag u c i d ↔
    (u.p.region.child u.p.G (c.split.bond i)).port d := by
  refine Iff.trans ?_ (u.p.region.child_port u.p.G (c.split.bond i) d).symm
  rw [flag,Bool.or_eq_true,u.s.marked,←owned]
  simp

structure Grid where
  vertices : Enumeration (sector u c i).Vertex
  darts : Enumeration (sector u c i).Dart
  start : (sector u c i).Dart
  map : Layout (sector u c i).Vertex (sector u c i).Dart
  same : map = (sector u c i).small

def grid (cap : u.p.h ≤ 2^k) : Meter (Grid u c i) :=
  letI : Inhabited u.p.D := ⟨u.s.start⟩
  let pick := Slots.pick u.p.G.darts (keep u c i) u.s.start
  have selected := (kept u c i _).mp (Slots.picked u.p.G.darts (keep u c i) u.s.start
    (by obtain ⟨d,h⟩ := (sector u c i).has; exact ⟨_,(kept u c i d).mpr h⟩))
  let d : (sector u c i).Dart := ⟨pick.out,selected⟩
  letI : Inhabited (sector u c i).Dart := ⟨d⟩
  let t := Enumeration.image u.p.G.vertices u.p.G.darts u.p.A.vertex (keep u c i)
  have active (v) : t.out v ↔ u.p.A.Active (sector u c i).keep v :=
    (Enumeration.image_spec _ _ _ _ (kept u c i) (Nat.le_trans u.p.vertices cap)).1 v
  let v := Enumeration.filtered u.p.G.vertices t.out active (Nat.le_trans u.p.vertices cap)
  let a := Enumeration.filtered u.p.G.darts (keep u c i) (kept u c i) cap
  let r := OrbitArray.build u.p.G.darts (OrbitArray.step u.p.A.rot (keep u c i)) k
  let endAt (x : (sector u c i).Dart) := (r.out (u.p.A.rot x.val)).jump
  have rotation (x : (sector u c i).Dart) :
      endAt x = ((sector u c i).small.rot x).val :=
    OrbitArray.find u.p.G.darts _ (kept u c i) u.p.G.stars cap x
  let next (x : (sector u c i).Dart) : (sector u c i).Dart :=
    ⟨endAt x,by rw [rotation]; exact ((sector u c i).small.rot x).property⟩
  let y := Slots.store a.out.ix (fun x => Meter.unit (next x))
  let m : Layout (sector u c i).Vertex (sector u c i).Dart :=
    ⟨fun z => ⟨u.p.A.vertex z.val,z.val,z.property,rfl⟩,
     fun z => ⟨u.p.A.rev z.val,((sector u c i).sym _).mp z.property⟩,
     Slots.atKey a.out.ix y.out⟩
  have same : m = (sector u c i).small := by
    have rot : m.rot = (sector u c i).small.rot := by
      funext x
      unfold m y
      dsimp only
      rw [Slots.load]
      exact Subtype.ext (rotation _)
    exact congrArg (fun R => Layout.mk m.vertex m.rev R) rot
  ⟨⟨v.out,a.out,d,m,same⟩,pick.work+t.work+v.work+a.work+r.work+y.work+10⟩

def gridCost (n h k : Nat) := (4*h+2)+Enumeration.imageCost n h k+
  Enumeration.fee n k+Enumeration.fee h k+OrbitArray.roundsCost h k+(2+5*h)+10

theorem bill (cap : u.p.h ≤ 2^k) :
    (grid u c i cap).work ≤ gridCost u.p.n u.p.h k := by
  letI : Inhabited u.p.D := ⟨u.s.start⟩
  have a := (Enumeration.image_spec u.p.G.vertices u.p.G.darts u.p.A.vertex _
    (kept u c i) (Nat.le_trans u.p.vertices cap)).2
  have r := (OrbitArray.build_spec u.p.G.darts (OrbitArray.step u.p.A.rot (keep u c i)) k).2
  have b := Nat.le_trans (Nat.le_of_eq (Enumeration.filtered_size u.p.G.darts _
    (kept u c i) cap)) (u.p.G.darts.bound _)
  unfold grid gridCost
  dsimp only
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left a _) (Enumeration.filtered_cost ..))
    (Enumeration.filtered_cost ..)) r) ?_) _
  exact Nat.le_trans (Slots.cost _ (k:=1) (fun _ => Nat.le_refl _))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _)

end Carve
end Diameter
