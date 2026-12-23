module

public import Diameter.StitchMap

@[expose] public section

/-!
# Describing a triangulation by its oriented triangle sides

Side one runs from position two to position one. Side two runs
from position three to position two, and so on.
-/

namespace Diameter.Sides

open Planar.QCircuit Planar.Target

inductive Side where
  | one
  | two
  | three
  deriving DecidableEq, Inhabited

open Side

def succ : Side → Side
  | one => two
  | two => three
  | three => one

def index : Index Side 3 :=
  ⟨fun i => match i with | one => 0 | two => 1 | three => 2,
    fun i => if i.val = 0 then one else if i.val = 1 then two else three,
    fun i => by cases i <;> rfl,fun i => by
      have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases e with rfl|rfl|rfl <;> rfl⟩

abbrev Incidence (T : Type) := T × Side

def advance {T : Type} (d : Incidence T) : Incidence T := (d.1,succ d.2)

theorem regions (T : Type) : Orbits (advance (T:=T)) Prod.fst := by
  refine ⟨fun t => ⟨(t,one),rfl⟩,?_⟩
  rintro ⟨t,a⟩ ⟨s,b⟩
  refine ⟨fun h => ?_,Along.invariant (fun _ => rfl)⟩
  change t = s at h
  subst s
  cases a <;> cases b <;> first | exact .refl | exact .more .refl | exact .more (.more .refl)

structure Join (V T : Type) where
  atV : Incidence T → V
  pair : Incidence T → Incidence T
  both : ∀ i, pair (pair i) = i
  ends : ∀ i, atV (pair i) = atV (advance i)
  diff : ∀ i, atV i ≠ atV (advance i)
  full : ∀ v, ∃ i, atV i = v
  dual : ∀ P : T → Prop, (∀ i, P i.1 → P (pair i).1) → ∀ s t, P s → P t

namespace Join

variable {V T : Type} {n f : Nat} (a : Join V T)

def map : Layout V (Incidence T) := ⟨a.atV,a.pair,fun d => advance (a.pair d)⟩

theorem next : a.map.next = advance := by funext d; simp [Layout.next,map,a.both]

theorem triangle : a.map.Tri := by
  rw [Layout.Tri,a.next]
  rintro ⟨t,i⟩
  cases i <;> rfl

theorem loopless : a.map.Loopless := by
  intro d
  change a.atV d ≠ a.atV (a.pair d)
  rw [a.ends]
  exact a.diff _

def sphere (I : Index V n) (J : Index T f) (count : 2*(n+f) = f*3+4) (t : T) :
    a.map.Sphere Prod.fst n (f*3) f :=
  ⟨by
    refine StitchMap.valid (A:=a.map) (face:=Prod.fst) I (J.times index) J a.both ?_ ?_ ?_ a.full a.dual count (t,one)
    · intro d e
      exact a.loopless d (congrArg a.atV e.symm)
    · rw [a.next]
      exact regions _
    intro d
    change a.atV (advance (a.pair d)) = a.atV d
    rw [←a.ends,a.both],
    I,J.times index,J,count⟩

end Join
end Diameter.Sides
