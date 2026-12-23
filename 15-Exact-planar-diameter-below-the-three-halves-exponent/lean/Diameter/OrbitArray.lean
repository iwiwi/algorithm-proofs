module

public import Diameter.Enumeration

@[expose] public section

/-!
# Array implementation of doubling on an orbit

The same computation gives the new rotation after deleting darts
and the least dart on each new face. Each round is materialized.
-/

namespace Diameter.OrbitArray

open Planar.QCircuit Planar.QFace

variable {D F : Type} {h k : Nat} {I : Index D h} {S : D → Prop}
  {f : D → D} {a : D → F}

def roundsCost (h k : Nat) := (k+1)*(5+12*h)

section
variable [Inhabited D]

local instance : Inhabited (Entry D) := ⟨⟨default,default⟩⟩

def fill (I : Index D h) (g : D → Entry D) : Meter (D → Entry D) :=
  let a := Slots.store I (fun x => (⟨g x,8⟩ : Meter _))
  ⟨Slots.atKey I a.out,a.work+3⟩

theorem fill_eq (I : Index D h) (g : D → Entry D) :
    (fill I g).out = g := by
  funext x
  simp [fill]

theorem fill_cost (I : Index D h) (g : D → Entry D) : (fill I g).work ≤ 5+12*h := by
  have t := Slots.cost I (g:=fun x => (⟨g x,8⟩ : Meter _)) (fun _ => Nat.le_refl 8)
  exact Nat.le_trans (Nat.add_le_add_right t _) (by omega)

def build (I : Index D h) (f : D → D) : Nat → Meter (D → Entry D)
  | 0 => fill I (fun x => ⟨f x,x⟩)
  | k+1 =>
    let t := build I f k
    (fill I (double I t.out)).add t.work

theorem build_spec (I : Index D h) (f : D → D) (k : Nat) :
    (build I f k).out = run I f k ∧ (build I f k).work ≤ roundsCost h k := by
  induction k with
  | zero => simp [build,run,fill_eq,roundsCost,fill_cost]
  | succ k ih =>
    rw [build,Meter.add_out,Meter.add_work,fill_eq,run,ih.1]
    exact ⟨rfl,by
      rw [roundsCost,Nat.succ_mul]
      exact Nat.add_le_add ih.2 (fill_cost _ _)⟩

end

def step (f : D → D) (test : D → Bool) (x : D) : D := if test x then x else f x

theorem skip {test : D → Bool} (ok : ∀ x, test x ↔ S x) {x : D} (i j : Nat)
    (lim : i ≤ j) (hit : S (visit f x i)) : Skip f S x (visit (step f test) x j) := by
  by_cases u : S x
  · have same : visit (step f test) x j = x := by
      clear lim
      induction j with
      | zero => rfl
      | succ j ih => rw [visit,ih,step,ite_eq_left ((ok _).mpr u)]
    rw [same]
    exact .hit u
  cases i with
  | zero => exact (u hit).elim
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.add_comm,plus,show visit (step f test) x 1 = f x from
        ite_eq_right (mt (ok _).mp u)]
      rw [Nat.add_comm,plus] at hit
      exact .pass u (skip ok i j (by omega) hit)
termination_by i

theorem find [Inhabited D] (I : Index D h) (test : D → Bool) (ok : ∀ x, test x ↔ S x)
    (o : Orbits f a) (cap : h ≤ 2^k) (x : {d // S d}) :
    ((build I (step f test) k).out (f x.val)).jump = (o.jump S x).val := by
  rw [(build_spec ..).1,(pass ..).after]
  obtain ⟨i,lt,r⟩ := short I (o.backward x.val)
  exact (skip ok i _ (by omega) (r.symm ▸ x.property)).unique (o.advance S x)

structure Naming (I : Index D h) (f : D → D) where
  faces : Enumeration (Representatives I f)
  name : D → Representatives I f
  correct : ∀ d, (name d).val = label I f d

def names [Inhabited D] (I : Index D h) (f : D → D) (o : Orbits f a)
    (cap : h ≤ 2^k) : Meter (Naming I f) :=
  let t := build I f (rounds h)
  let rep (d : D) := (t.out d).least
  let test (d : D) := decide (I.key (rep d) = I.key d)
  have eq : rep = label I f := by
    unfold rep t
    rw [(build_spec ..).1]
    rfl
  have ok (d : D) : test d ↔ label I f d = d := by
    simp only [test,eq,decide_eq_true_eq]
    exact ⟨I.inj,fun e => congrArg I.key e⟩
  let q := Enumeration.filtered I test ok cap
  have mem (d : D) : label I f (rep d) = rep d := by
    rw [eq]
    exact (name I f o d).property
  ⟨⟨q.out,fun d => ⟨rep d,mem d⟩,fun d => congrFun eq d⟩,t.work+q.work+rounds h+5⟩

def nameCost (h k : Nat) := roundsCost h (rounds h)+Enumeration.fee h k+rounds h+5

theorem names_cost [Inhabited D] (I : Index D h) (f : D → D) (o : Orbits f a)
    (cap : h ≤ 2^k) :
    (names I f o cap).work ≤ nameCost h k :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (build_spec _ _ _).2 (Enumeration.filtered_cost _ _ _ _)) _) _

theorem actual (g : Naming I f) (o : Orbits f a) :
    g.name = name I f o := funext (fun x => Subtype.ext (g.correct x))

theorem orbits (g : Naming I f) (o : Orbits f a) :
    Orbits f g.name := by rw [actual g o]; exact label_orbits I o

end Diameter.OrbitArray
