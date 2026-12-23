module

public import Diameter.Near.End

@[expose] public section

/-!
# Sparse lookup of the incident distances
-/

namespace Diameter.Near

open Planar.QCircuit Planar.Credit Meter



open Cycles Analysis

variable {X Y : Type} {N h B k : Nat} {δ : X → X → Int} {P : X → X → Prop}
  (I : Index X N) (J : Index Y h) (up : Y → X × X)

def key (a : X × X) := code (I.times I) a

abbrev Table (X : Type) := Trie (Answers X)

def readAt (r : Table X) (a : X × X) : Meter Int :=
  let u := r.key (key I a)
  match u.out with
  | [] => ⟨0,u.work+2⟩
  | v::_ => ⟨v.2,u.work+2⟩

def extract (xs : Meter (Answers X)) : Meter (Array Int) :=
  let t := Scatter.fold (fun y => key I y.1) xs.out
  (Slots.store J (fun d => readAt I t.out (up d))).add (xs.work+t.work+4)

theorem read_cost (fit : N*N ≤ 2^k) (r : Table X) (a : X × X) :
    (readAt I r a).work ≤ k+1+2 := by
  have l : key I a < 2^k := (codes (I.times I) fit).size a
  have c := r.key_cost l
  simp only [readAt]
  split <;> exact Nat.add_le_add_right c _

theorem read_value {l : Answers X} (ok : Complete δ l P) {x y} (h : P x y) :
    (readAt I (Scatter.fold (fun a => key I a.1) l).out (x,y)).out = δ x y := by
  let t := Scatter.fold (fun a => key I a.1) l
  have mem (z) : z ∈ (t.out.key (key I (x,y))).out ↔ z ∈ l ∧ z.1 = (x,y) := by
    simp only [t,Scatter.folded,List.mem_filter,decide_eq_true_eq]
    exact and_congr Iff.rfl ⟨fun e => (I.times I).inj (Fin.ext e),congrArg (key I)⟩
  have p := (mem _).mpr ⟨ok.2 x y h,rfl⟩
  change (readAt I t.out (x,y)).out = _
  dsimp only [readAt]
  generalize e : (t.out.key (key I (x,y))).out = xs at *
  cases xs with
  | nil => contradiction
  | cons z xs =>
    obtain ⟨m,u⟩ := (mem z).mp (List.mem_cons_self ..)
    have b := ok.1 _ m
    rw [u] at b
    exact b

theorem extract_spec (b : Base B k)
    (arcs : Power B h (E+5000)) (fit : N*N ≤ 2^k)
    (valid : ∀ d, P (up d).1 (up d).2) {xs : Meter (Answers X)}
    (ok : Complete δ xs.out P) (c : Power B (expense xs) (lastBudget+50)) :
    let t := extract I J up xs
    (∀ d, Slots.atKey J t.out d = δ (up d).1 (up d).2) ∧
      Power B t.work (lastBudget+100) := by
  let t := Scatter.fold (fun y => key I y.1) xs.out
  refine ⟨?_,?_⟩
  · intro d
    simp only [extract,add_out,Slots.load]
    exact read_value I ok (valid d)
  have f : t.work ≤ 1+xs.out.length*(2*k+6) :=
    Scatter.fold_cost (g:=fun y : (X × X) × Int => key I y.1) (fun y => (codes (I.times I) fit).size y.1) _
  have a : Power B xs.out.length (lastBudget+50) := c.down (Nat.le_add_left ..)
  have r : Power B xs.work (lastBudget+50) := c.down (Nat.le_add_right ..)
  apply Power.down _ (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left f xs.work) 4)
    (Slots.cost J (fun d => read_cost I fit t.out (up d))))
  power_setup b
  closed_cost

end Diameter.Near
