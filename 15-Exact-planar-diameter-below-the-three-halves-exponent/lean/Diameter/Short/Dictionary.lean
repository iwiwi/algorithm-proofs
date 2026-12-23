module

public import Diameter.Sheets

@[expose] public section

/-!
# A comparison dictionary with a separate charge for insertions

The left side of a comparison has been materialized. The right side need only
provide a position, a prefix test and a first coordinate. This asymmetry lets
a hit avoid reading the full row, even when every insertion is expensive.
-/

namespace Diameter.Short

open Planar.QCircuit Envelope Meter Names

/-- The monotone prefix may be empty or the whole domain. -/
theorem locate {n c k : Nat} {p : Nat → Meter Bool}
    (lit : n < 2^k) (fee : ∀ i, i < n → (p i).work ≤ c)
    (closed : ∀ i j, i < j → j < n → (p j).out = true → (p i).out = true) :
    let z := bisect p 0 n
    z.out ≤ n ∧ (∀ i, i < n → ((p i).out = true ↔ i < z.out)) ∧
    z.work ≤ 1+(c+1)*k := by
  obtain ⟨s,⟨bound,fail⟩,least⟩ := Planar.least_witness
    (fun i => i ≤ n ∧ (i < n → (p i).out ≠ true)) (c:=n) ⟨Nat.le_refl _,by omega⟩
  have seg (i) (hi : i < n) : (p i).out = true ↔ i < s := by
    constructor
    · intro yes
      rcases Nat.lt_trichotomy i s with a|e|b
      · exact a
      · subst i; exact (fail hi yes).elim
      exact (fail (by omega) (closed s i b hi yes)).elim
    intro lt
    exact Classical.byContradiction fun no =>
      (Nat.not_le.mpr lt) (least i ⟨by omega,fun _ => no⟩)
  obtain ⟨hit,w⟩ := bisect_spec (p:=p) (fee:=c) lit (Nat.zero_le s) (by omega) (by
    intro i _ hi
    exact ⟨seg i (by omega),fee i (by omega)⟩)
  exact ⟨hit ▸ bound,by rw [hit]; exact seg,w⟩

structure Indexing (X C : Type) where
  get : X → Nat → Meter Int
  make : X → Meter C
  le : C → X → Meter Bool
  back : C → X → Meter Bool

structure Valid (a : Indexing X C) (f : X → Nat → Int) (m d e u : Nat) : Prop where
  get : ∀ x i, i < m → (a.get x i).out = f x i ∧ (a.get x i).work ≤ e
  make : ∀ x, (a.make x).work ≤ u
  le : ∀ x y, ((a.le (a.make x).out y).out = true ↔ Lex (delta f) m 0 x y) ∧
    (a.le (a.make x).out y).work ≤ d
  back : ∀ x y, ((a.back (a.make x).out y).out = true ↔ Lex (delta f) m 0 y x) ∧
    (a.back (a.make x).out y).work ≤ d

variable {X C : Type} {n m d e u k r : Nat}
  {f : X → Nat → Int} {a : Indexing X C} {xs : List (X × C)} {x : X}

def Before (f : X → Nat → Int) (m : Nat) (x y : X × C) :=
  strict (delta f) m x.1 y.1

structure Sorted (a : Indexing X C) (f : X → Nat → Int) (m : Nat)
    (xs : List (X × C)) : Prop where
  stored : ∀ y ∈ xs, y.2 = (a.make y.1).out
  order : xs.Pairwise (Before f m)

def seekAt (a : Indexing X C) (xs : List (X × C)) (x : X) (i : Nat) : Meter Bool :=
  if h : i < xs.length then (a.le xs[i].2 x).add 2 else ⟨false,1⟩

def seek (a : Indexing X C) (xs : List (X × C)) (x : X) :=
  bisect (seekAt a xs x) 0 xs.length

def agrees (a : Indexing X C) (xs : List (X × C)) (x : X) (i : Nat) : Meter Bool :=
  if h : 0 < i ∧ i ≤ xs.length then (a.back xs[i-1].2 x).add 2 else ⟨false,1⟩

def query (d k : Nat) := 1+(d+2+1)*k

variable (v : Valid a f m d e u) (o : Sorted a f m xs)
  (cap : xs.length < 2^k)
include v o cap in
theorem seek_spec (x : X) :
    let z := seek a xs x
    z.out ≤ xs.length ∧
      (∀ i (hi : i < xs.length), Lex (delta f) m 0 xs[i].1 x ↔ i < z.out) ∧
      z.work ≤ query d k := by
  have ans (i : Nat) (hi : i < xs.length) :
      ((seekAt a xs x i).out = true ↔ Lex (delta f) m 0 xs[i].1 x) ∧
      (seekAt a xs x i).work ≤ d+2 := by
    rw [seekAt,dite_eq_left hi,o.stored _ (List.getElem_mem hi)]
    obtain ⟨yes,w⟩ := v.le xs[i].1 x
    exact ⟨yes,by rw [Meter.add_work];omega⟩
  obtain ⟨l,p,w⟩ := locate (p:=seekAt a xs x) cap (fun i hi => (ans i hi).2) (by
    intro i j lt hj ok
    have hi := Nat.lt_trans lt hj
    have rel := List.pairwise_iff_getElem.mp o.order i j hi hj lt
    exact (ans i hi).1.mpr (rel.1.trans ((ans j hj).1.mp ok)))
  exact ⟨l,fun i hi => (ans i hi).1.symm.trans (p i hi),w⟩

include v o in
theorem same_spec (x : X) (i : Nat) (hi : i ≤ xs.length) :
    ((agrees a xs x i).out = true ↔ ∃ p : 0 < i, Lex (delta f) m 0 x xs[i-1].1) ∧
    (agrees a xs x i).work ≤ d+2 := by
  by_cases h : 0 < i
  · rw [agrees,dite_eq_left ⟨h,hi⟩,o.stored _ (List.getElem_mem _)]
    obtain ⟨yes,w⟩ := v.back xs[i-1].1 x
    exact ⟨yes.trans ⟨fun t => ⟨h,t⟩,fun ⟨_,t⟩ => t⟩,by rw [Meter.add_work];omega⟩
  rw [agrees,dite_eq_right (by omega)]
  exact ⟨iff_of_false (by decide) (fun ⟨t,_⟩ => h t),by simp⟩

include v o cap in
theorem hit (x : X)
    (existsRep : ∃ y ∈ xs, Lex (delta f) m 0 y.1 x ∧ Lex (delta f) m 0 x y.1) :
    let z := seek a xs x
    (∃ h : z.out-1 < xs.length,
       ∀ j, j < m → delta f x j = delta f xs[z.out-1].1 j) ∧
      z.work ≤ query d k := by
  obtain ⟨_,p,w⟩ := seek_spec v o cap x
  obtain ⟨y,mx,l,b⟩ := existsRep
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mx
  have less := (p i hi).mp l
  have eq : (seek a xs x).out-1 = i := by
    apply Nat.le_antisymm _ (by omega)
    apply Nat.le_of_not_gt
    intro lt
    have upper := (seek_spec v o cap x).1
    have endAt : (seek a xs x).out-1 < xs.length := by omega
    have rel := List.pairwise_iff_getElem.mp o.order i _ hi endAt lt
    exact rel.2 (((p _ endAt).mpr (by omega)).trans b)
  dsimp only
  rw [eq]
  exact ⟨⟨hi,fun j h => b.eq l j h⟩,w⟩

end Diameter.Short
