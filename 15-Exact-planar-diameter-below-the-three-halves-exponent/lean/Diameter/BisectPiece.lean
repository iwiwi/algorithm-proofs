module

public import Diameter.ChildCost

@[expose] public section

/-!
# Two kinds of balanced split

First reduce the dart count. Once below the target size, reduce the
number of corners of holes. No restriction on the number of holes is
needed to apply the splitter.
-/

namespace Diameter.Carve

open Planar.QCircuit Planar.QPiece Decor Growth

variable {X Y : Type} {G : Layout X Y} {k r L : Nat} {u v w : Patch G} {b : Bool}

structure Common (u v w : Patch G) : Prop where
  cover : Children u v w
  left : v.p.h ≤ u.p.h
  right : w.p.h ≤ u.p.h
  fewL : v.p.holes ≤ u.p.holes+1
  fewR : w.p.holes ≤ u.p.holes+1
  size : v.p.h+w.p.h ≤ u.p.h+2*u.p.jump
  marks : v.p.marks+w.p.marks ≤ u.p.marks+2*u.p.jump

def Reduced (b : Bool) (u v : Patch G) :=
  12*v.p.load (mode b) ≤ 11*u.p.load (mode b)+12+12*u.p.jump

def split (u : Patch G) (b : Bool) (room : 7*u.p.h+2 < 2^k)
    (large : 12 ≤ u.p.load (mode b)) : Meter (Patch G × Patch G) :=
  let c := u.s.decideCut b room large
  let l := child u c.out false (k:=k) (by omega)
  let r := child u c.out true (k:=k) (by omega)
  ⟨(l.out,r.out),c.work+l.work+r.work+4⟩

theorem grid_load (c : Choice u.p b) (i : Bool) (g : Grid u c i) (cap : u.p.h ≤ 2^k) :
    let v := (g.patch cap).out
    v.p.h = (c.split.piece i).h ∧ v.p.marks = (c.split.piece i).marks ∧
    v.p.holes ≤ (c.split.piece i).holes ∧ Reduced b u v := by
  refine ⟨g.volume,g.marks,g.holes,?_⟩
  cases b with
  | false =>
    change 12*(g.patch cap).out.p.h ≤ 11*u.p.h+12+12*u.p.jump
    rw [g.volume]; exact c.split.volume i
  | true =>
    change 12*(g.patch cap).out.p.marks ≤ 11*u.p.marks+12+12*u.p.jump
    rw [g.marks]; exact c.split.boundary i

theorem child_load (c : Choice u.p b) (i : Bool) (cap : u.p.h ≤ 2^k) :
    let v := (child u c i cap).out
    v.p.h = (c.split.piece i).h ∧ v.p.marks = (c.split.piece i).marks ∧
    v.p.holes ≤ (c.split.piece i).holes ∧ Reduced b u v :=
  grid_load c i (grid u c i cap).out cap

theorem split_spec (room : 7*u.p.h+2 < 2^k) (large : 12 ≤ u.p.load (mode b)) :
    let t := split u b room large
    Common u t.out.1 t.out.2 ∧ Reduced b u t.out.1 ∧ Reduced b u t.out.2 ∧
    t.work ≤ base k ^ 64 * u.p.h := by
  let c := (u.s.decideCut b room large).out
  have cap : u.p.h ≤ 2^k := by omega
  obtain ⟨lh,lm,lf,pl⟩ := child_load c false cap
  obtain ⟨rh,rm,rf,pr⟩ := child_load c true cap
  refine ⟨⟨cover u c cap,?_,?_,Nat.le_trans lf (c.split.count_holes _),
    Nat.le_trans rf (c.split.count_holes _),?_,?_⟩,pl,pr,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq lh) (c.split.monotone _)
  · exact Nat.le_trans (Nat.le_of_eq rh) (c.split.monotone _)
  · exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq lh) (Nat.le_of_eq rh)) c.split.total_size
  · exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq lm) (Nat.le_of_eq rm)) c.split.total_marks
  have pos := positive u
  have a : Linear k u.p.h (u.s.decideCut b room large).work 60 :=
    Nat.le_trans (u.s.choose_cost ..) (choose_linear ..)
  have l : Linear k u.p.h (child u c false cap).work 32 :=
    Nat.le_trans (child_cost ..) (package_cost room)
  have r : Linear k u.p.h (child u c true cap).work 32 :=
    Nat.le_trans (child_cost ..) (package_cost room)
  change (u.s.decideCut b room large).work+(child u c false cap).work+
    (child u c true cap).work+4 ≤ _
  exact expand (Linear.sum (Linear.sum (Linear.sum a l) r) (Linear.const pos
    (Scalar.lit (by decide)))) (by decide)

def divide (u : Patch G) (b : Bool) (k : Nat) : Meter (Option (Patch G × Patch G)) :=
  if room : 7*u.p.h+2 < 2^k then
    let m := if b then u.load else Meter.unit u.p.h
    if large : 12 ≤ m.out then
      have big : 12 ≤ u.p.load (mode b) := by
        cases b
        · exact large
        · change 12 ≤ u.p.marks
          rw [←u.measure]; exact large
      let z := split u b room big
      ⟨some z.out,m.work+z.work+4⟩
    else ⟨none,m.work+4⟩
  else ⟨none,1⟩

def Ready (r L : Nat) (u : Patch G) := u.p.h ≤ r ∧ u.p.marks ≤ L*Layout.side r

def step (r L k : Nat) (u : Patch G) : Meter (Option (Patch G × Patch G)) :=
  if r < u.p.h then (divide u false k).add 3
  else if L*Layout.side r < u.load.out then
    (divide u true k).add (u.load.work+k+4)
  else ⟨none,u.load.work+k+4⟩

theorem divide_eq (room : 7*u.p.h+2 < 2^k) (large : 12 ≤ u.p.load (mode b)) :
    (divide u b k).out = some (split u b room large).out ∧
    (divide u b k).work ≤ base k ^ 67 * u.p.h := by
  let m := if b then u.load else Meter.unit u.p.h
  have a : 12 ≤ m.out := by
    cases b
    · exact large
    · change 12 ≤ u.load.out; rw [u.measure]; exact large
  have pos := positive u
  have ms : Linear k u.p.h m.work 3 := by
    have bound : m.work ≤ 4*u.p.h+1 := by cases b <;> simp [m,Patch.load,Meter.unit]
    apply Nat.le_trans bound
    apply expand
    · linear_count
    decide
  have ss : Linear k u.p.h (split u b room large).work 64 := (split_spec room large).2.2.2
  rw [divide,dite_eq_left room,dite_eq_left a]
  exact ⟨rfl,expand (Linear.sum (Linear.sum ms ss) (Linear.const pos
    (Scalar.lit (by decide)))) (by decide)⟩

end Diameter.Carve
