module

public import Diameter.LevelPairs

@[expose] public section

/-!
# The constant-width calls

The largest parent size plus one serves as the frequency threshold.
No group can exceed it. The same machinery for exceptional blocks
is counted in the upper bound.
-/

namespace Diameter.Carve

open Planar.QCircuit Opening

variable {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {n h f k z t R N H L M r d P C A : Nat} {o : Origin G}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {g last : Layer G}
  {gs : List (Layer G)} {rs : List Nat} {root : Patch G} {xs : List (Patch G)}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (a : Sizes) (clear : Clear a n h f k)
  (bonus : Reward o.Point)

variable [Inhabited o.Point]

def middle (g : Layer G) : Meter (Records o.Point) :=
  (outerLayer S tri ok (SizesAt a g) (atClear clear g) bonus none g).add (5*g.length+3)

def middles (gs : List (Layer G)) := Wide.gather gs (middle S tri ok a clear bonus)

def Priced (o : Origin G) (face : Y → F) (a : Sizes) (n h f H k P : Nat) (g : Layer G) :=
  ∃ r d L C, Refines r L d (height k) g ∧
    OuterLimits g face n h f H 0 0 1 C (SizesAt a g) (o:=o) (k:=k) none ∧
    5*(parents g).length+3+outerFee C (parents g).length (children g).length ≤ P

variable {bonus a}

theorem middle_spec (data : Costs o δ bonus a ht n h) (big : n+h+f+1 ≤ H)
    (q : Priced o face a n h f H k P g) :
    let w := middle S tri ok a clear bonus g
    Records.Valid (score δ bonus) w.out (separate g) ∧ expense w ≤ P := by
  obtain ⟨_,_,_,_,div,price,bound⟩ := q
  obtain ⟨yes,c⟩ := outerLayer_spec S tri ok (atClear clear g) (atCosts data g) big div price
  rw [parent_len] at bound c
  exact ⟨yes,Nat.le_trans (Nat.le_of_eq (expense_add ..)) (Nat.le_trans (Nat.add_le_add_left c _) bound)⟩

theorem middles_spec (data : Costs o δ bonus a ht n h) (big : n+h+f+1 ≤ H)
    (q : ∀ g ∈ gs, Priced o face a n h f H k P g) :
    let w := middles S tri ok a clear bonus gs
    Records.Valid (score δ bonus) w.out (fun x y => ∃ g ∈ gs, separate g x y) ∧
      expense w ≤ flatFee P gs.length := by
  let f := middle S tri ok a clear bonus
  have step := fun g m => middle_spec S tri ok clear data big (q g m)
  exact ⟨Wide.records (f:=f) (r:=separate) (fun g m => (step g m).1),
    Wide.flatBound (f:=f) (fun g m => (step g m).2)⟩

end Diameter.Carve
