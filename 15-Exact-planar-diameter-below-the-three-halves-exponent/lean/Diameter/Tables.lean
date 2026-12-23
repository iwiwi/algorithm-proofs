module

public import Diameter.Meter
public import Diameter.Rotation.QMass

@[expose] public section

/-!
# Explicit tables and max/min reductions

Count a visit for each item, in addition to the work of the supplied
procedure on the item. Empty tables incur their own constant charge.
-/

namespace Diameter.Meter

open Planar.Credit Planar.QCircuit

variable {X A : Type} {xs : List X} {f : X → Meter A} {n d : Nat}

/-- Store indexed results of the applications in the given order. The
output projection uses the values only. The counter also pays for the
intermediate list, the array creation and one traversal. -/
def array (xs : List X) (f : X → Meter A) : Meter (Array A) :=
  let ys := xs.map f
  ⟨(ys.map Meter.out).toArray,1 + 3*xs.length + total (fun x => (f x).work) xs⟩

theorem array_work (h : ∀ x ∈ xs, (f x).work ≤ d) :
    (array xs f).work ≤ 1 + (d+3)*xs.length := by
  have := total_bound xs h
  simp only [array]
  rw [Nat.add_mul]
  omega

def tabulate (n : Nat) (f : Nat → Meter A) := array (List.range n) f

theorem tabulate_work {g : Nat → Meter A} (h : ∀ i, i < n → (g i).work ≤ d) :
    (tabulate n g).work ≤ 1 + (d+3)*n := by
  simpa [tabulate] using array_work (xs:=List.range n) (f:=g)
    (fun i m => h i (List.mem_range.mp m))

theorem tabulate_read [Inhabited A] {g : Nat → Meter A} {i : Nat} (inside : i < n) :
    (read (tabulate n g).out i).out = (g i).out := by
  simp [tabulate,array,read,inside]

@[simp] theorem tabulate_size (g : Nat → Meter A) (n : Nat) :
    (tabulate n g).out.size = n := by simp [tabulate,array]

/-- Maximize a signed integer score. The singleton base case prevents an
arbitrary initial value from participating in a nonempty maximum. -/
def highest (f : X → Meter Int) : List X → Meter Int
  | [] => ⟨0,1⟩
  | [x] => (f x).add 1
  | x::y::ys =>
    let a := f x
    let b := highest f (y::ys)
    ⟨max a.out b.out, a.work+b.work+1⟩

theorem highest_work {g : X → Meter Int} (ne : xs ≠ [])
    (h : ∀ x ∈ xs, (g x).work ≤ d) :
    (highest g xs).work ≤ (d+1)*xs.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have c := h x (by simp)
    cases xs with
    | nil => simp only [highest,add_work,List.length_singleton,Nat.mul_one]; omega
    | cons y ys =>
      have w := ih (by simp) (fun z m => h z (List.mem_cons_of_mem _ m))
      rw [highest,List.length_cons,Nat.mul_succ]
      dsimp only
      omega

theorem highest_spec (g : X → Meter Int) (v : Int) (ne : xs ≠ []) :
    v ≤ (highest g xs).out ↔ ∃ x ∈ xs, v ≤ (g x).out := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [highest]
    | cons y ys =>
      have h := ih (by simp)
      rw [highest]
      dsimp only
      rw [show ∀ z w : Int, v ≤ max z w ↔ v ≤ z ∨ v ≤ w from fun z w => by omega,h]
      simp

/-- Minimize by negation. -/
def lowest (f : X → Meter Int) (xs : List X) : Meter Int :=
  let r := highest (fun x => ⟨-(f x).out,(f x).work+1⟩) xs
  ⟨-r.out,r.work+1⟩

theorem lowest_work {g : X → Meter Int} (ne : xs ≠ [])
    (h : ∀ x ∈ xs, (g x).work ≤ d) :
    (lowest g xs).work ≤ 1+(d+2)*xs.length := by
  have t := highest_work (g:=fun x => ⟨-(g x).out,(g x).work+1⟩)
    ne (d:=d+1) (fun x m => Nat.add_le_add_right (h x m) 1)
  dsimp only [lowest]
  exact Nat.le_trans (Nat.add_le_add_right t _) (Nat.le_of_eq (Nat.add_comm ..))

theorem lowest_spec (g : X → Meter Int) (v : Int) (ne : xs ≠ []) :
    v ≤ (lowest g xs).out ↔ ∀ x ∈ xs, v ≤ (g x).out := by
  have h := highest_spec (fun x => ⟨-(g x).out,(g x).work+1⟩) (1-v) ne
  dsimp only [lowest] at *
  constructor
  · intro le x m
    apply Classical.byContradiction
    intro no
    have := h.mpr ⟨x,m,by omega⟩
    omega
  · intro all
    have neg : ¬ ∃ x ∈ xs, 1-v ≤ -(g x).out := by
      rintro ⟨x,m,lt⟩
      have := all x m
      omega
    apply Classical.byContradiction
    intro bad
    exact neg (h.mp (by omega))

end Diameter.Meter
