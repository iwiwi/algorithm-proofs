module
public import Reach.FindSplit

@[expose] public section

/-! At most four traversals and four comparisons of pairs of
columns for the two-pivot rule. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

abbrev Column := Nat → Option Nat

def select (m : Nat) (r s t u : Column) :=
  let I := List.range m
  match candidates r t I with
  | some w => one w
  | none =>
    match candidates s u I with
    | some w => one w
    | none => two (m/4) (candidates r s I) (candidates t u I)

theorem selected {r s t u} (h : Family (FamilyOn H pos v))
    (e : Hits (FamilyOn H pos v) 0 (v.length/4) r)
    (f : Hits (FamilyOn H pos v) (v.length/4) (2*(v.length/4)) s)
    (g : Hits (FamilyOn H pos v) (2*(v.length/4)) (3*(v.length/4)) t)
    (j : Hits (FamilyOn H pos v) (3*(v.length/4)) v.length u) :
    correctChoice H pos v (select v.length r s t u) := by
  have i : ∀ x, x ∈ List.range v.length → x < v.length := fun _ => List.mem_range.mp
  have p := best e g i
  have q := best f j i
  unfold select
  dsimp only
  cases c : candidates r t (List.range v.length) with
  | some w => rw [c] at p; exact wide_hit h p (by omega) (by omega)
  | none =>
    rw [c] at p
    cases d : candidates s u (List.range v.length) with
    | some w => rw [d] at q; exact wide_hit h q (by omega) (by omega)
    | none =>
      rw [d] at q
      exact two_hit h (narrow p q) (best e f i) (best g j i)

def pivots (l : List Arc) (pos : Nat → Nat) (v : List Nat) :=
  let q := v.length/4
  let S := sector l pos v
  select v.length (S 0 q) (S q (2*q)) (S (2*q) (3*q)) (S (3*q) v.length)

theorem balanced (h : Family (Real H pos n)) (g : Agrees H pos v l) (q : Ordered n v) :
    correctChoice H pos v (pivots l pos v) :=
  selected (hereditary h q) (sector_hits g _ _) (sector_hits g _ _)
    (sector_hits g _ _) (sector_hits g _ _)

end Reach.Brush
