module
public import Reach.BayOrbit

@[expose] public section

/-! Selection of the second departure uses the complement of the first orbit. No face identifiers are given as input. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]

def rest (v w : List Nat) := v.filter fun x => !Brush.marks w x

abbrev Pair := List Nat × List Nat
def take (t : Pair) (b : Bool) := if b then t.2 else t.1
def loops (D : Lookup) (v : List Nat) : Pair :=
  let t := scan D v
  (t,scan D (rest v t))
def rings (S : Sheet) := loops (directory S) (pins S)

omit [DecidableEq E] [DecidableEq F] in
theorem rest_iff {v w : List Nat} : n ∈ rest v w ↔ n ∈ v ∧ n ∉ w := by
  simp only [rest,List.mem_filter]
  rw [Bool.not_eq_true']
  exact and_congr_right (fun _ => Bool.eq_false_iff.trans (not_congr Brush.marked))

omit [DecidableEq E] [DecidableEq F] in
theorem Works.bound (h : Works S) (b) : (take (rings S) b).length ≤ S.length := by
  cases b
  · exact h.size (List.Subset.refl _)
  exact h.size (fun _ m => (rest_iff.mp m).1)

namespace Atlas
variable (h : Atlas p d r a k L i u j S)
include h

theorem new_pin (v : unglued p a k x) (n) :
    n ∈ rest (pins S) (orbit (directory S) (j x)) ↔
      ∃ y, unglued p a k y ∧ tag d i y ≠ tag d i x ∧ j y=n := by
  rw [rest_iff,h.pin]
  constructor
  · rintro ⟨⟨y,a,rfl⟩,m⟩
    exact ⟨y,a,fun e => m ((h.same v.1).mpr ⟨a.1,e⟩),rfl⟩
  rintro ⟨y,m,n,rfl⟩
  exact ⟨⟨_,m,rfl⟩,fun b => n ((h.same v.1).mp b).2⟩

theorem cases :
    ((∀ x, ¬unglued p a k x) ∧ rings S = ([],[])) ∨
    (∃ x, unglued p a k x ∧ (∀ y, unglued p a k y → tag d i y = tag d i x) ∧
      rings S = (orbit (directory S) (j x),[])) ∨
    ∃ x y, unglued p a k x ∧ unglued p a k y ∧ tag d i x ≠ tag d i y ∧
      rings S = (orbit (directory S) (j x),orbit (directory S) (j y)) := by
  cases e : pins S with
  | nil =>
    left
    refine ⟨fun x a => ?_,by simp [rings,e,loops,scan,rest]⟩
    have z := (h.pin _).mpr ⟨x,a,rfl⟩
    rw [e] at z; contradiction
  | cons n l =>
    right
    obtain ⟨x,v,rfl⟩ := (h.pin n).mp (by rw [e]; exact .head _)
    have q : scan (directory S) (pins S) = orbit (directory S) (j x) := by rw [e]; rfl
    rw [rings,loops]
    simp only [q]
    cases g : rest (pins S) (orbit (directory S) (j x)) with
    | nil =>
      left
      refine ⟨x,v,?_,rfl⟩
      intro y r
      apply Classical.byContradiction
      intro ne
      have z := (h.new_pin v _).mpr ⟨y,r,ne,rfl⟩
      rw [g] at z; contradiction
    | cons m l =>
      obtain ⟨y,k,n,rfl⟩ := (h.new_pin v m).mp (by rw [g]; exact .head _)
      exact .inr ⟨x,y,v,k,Ne.symm n,rfl⟩

end Atlas

end Reach.Bay
