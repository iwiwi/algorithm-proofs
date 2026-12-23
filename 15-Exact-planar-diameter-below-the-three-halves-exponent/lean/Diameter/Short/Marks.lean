module

public import Diameter.Short.Implicit

@[expose] public section

/-!
# Support minima and sums for each realized candidate
-/

namespace Diameter.Short

open Meter Columns RowTable

abbrev Marks := Array (Array (Int × Int))

def deviation (a : Library) (x : View) (k i : Nat) : Meter Int :=
  let u := offset a x i
  ⟨val a k i-u.out,u.work+4⟩

def stroke (a : Library) (x : View) (k i : Nat) : Meter (Int × Int) :=
  let g := deviation a x k
  let h := List.range (i+1)
  let l := lowest g h
  let s := addUp g h
  ⟨(l.out,s.out),l.work+s.work+(i+1)+5⟩

def mark (a : Library) (n : Nat) (x : View) : Meter Marks :=
  tabulate a.size (fun k => tabulate n (stroke a x k))

def stamp (r : Marks) (k i : Nat) := (read (read r k).out i).out

def strokeFee (n t : Nat) :=
  let v := 1+(evalFee t+2+4+2)*n
  v+v+n+5

def markFee (n t r : Nat) := 1+(1+(strokeFee n t+3)*n+3)*r

variable {a : Library} {x y : View} {n t b j i k r : Nat} {f g : Nat → Int}

variable (d : Describes a x f n t b)
include d

theorem stroke_spec (hi : i < n) (k : Nat) :
    let z := stroke a x k i
    (∀ u : Int, u ≤ z.out.1 ↔ ∀ h, h < i+1 → u ≤ val a k h - normalized f h) ∧
      z.out.2 = ((List.range (i+1)).map fun h => val a k h - normalized f h).sum ∧
      z.work ≤ strokeFee n t := by
  have q (h) (m : h ∈ List.range (i+1)) :
      (deviation a x k h).out = val a k h - normalized f h ∧
      (deviation a x k h).work ≤ evalFee t+2+4 := by
    have := List.mem_range.mp m
    obtain ⟨ans,w⟩ := value_spec d h (by omega)
    exact ⟨by rw [deviation]; simp only [ans],Nat.add_le_add_right w _⟩
  have non : List.range (i+1) ≠ [] := by simp
  obtain ⟨s,w⟩ := addUp_spec (fun h mh => (q h mh).2)
  refine ⟨fun u => (lowest_spec _ _ non).trans ?_,
    s.trans (congrArg List.sum (List.map_congr_left (fun h m => (q h m).1))),?_⟩
  · constructor
    · intro ok h mh
      have m := List.mem_range.mpr mh
      exact (q h m).1 ▸ ok h m
    intro ok h m
    rw [(q h m).1]
    exact ok h (List.mem_range.mp m)
  have v := lowest_work non (fun h mh => (q h mh).2)
  rw [List.length_range] at v w
  have := Nat.mul_le_mul_left (evalFee t+2+4+2) (show i+1 ≤ n from hi)
  dsimp only [stroke,strokeFee]
  omega

theorem mark_work (bound : a.size ≤ r) :
    (mark a n x).work ≤ markFee n t r := by
  have w := tabulate_work (n:=a.size) (fun k _ => tabulate_work (n:=n)
    (fun _ hi => (stroke_spec d hi k).2.2))
  exact Nat.le_trans w (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)

theorem stamped (hi : i < n) (hk : k < a.size) :
    let z := stamp (mark a n x).out k i
    (∀ u : Int, u ≤ z.1 ↔ ∀ h, h < i+1 → u ≤ val a k h - normalized f h) ∧
    z.2 = ((List.range (i+1)).map fun h => val a k h - normalized f h).sum := by
  simp only [stamp,mark,tabulate_read hk,tabulate_read hi]
  exact ⟨(stroke_spec d hi k).1,(stroke_spec d hi k).2.1⟩

/-- A coordinate of the normalized row is above a threshold precisely when
all the individual port bounds hold. -/
theorem above (hi : i < n) (z : Int) :
    z ≤ normalized f i ↔ ∀ j, j < x.p.size →
      z ≤ val a (key x.p j) i + Columns.first x.p j + (read x.l j).out - x.init := by
  have h := d.exact i hi
  dsimp only [point,raw] at h
  have q := residual_spec d.good x.l i (z + x.init - dist a x.p i 0)
  have init := d.first
  constructor
  · intro ge j hj
    dsimp [normalized] at ge
    have c := q.mp (by omega) j hj
    unfold contribution col dist at c
    unfold dist at h
    omega
  intro ge
  have c := q.mpr (fun j hj => by
    have := ge j hj
    unfold contribution col dist
    omega)
  dsimp [normalized]
  omega

end Diameter.Short
