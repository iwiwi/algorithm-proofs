module

public import Diameter.Columns

@[expose] public section

/-!
# A common residual for equivalent columns

Compute one exact minimum over the ports for each representative
column. For this part of the algorithm the ordinary local distances
are available as an array, computed once on the tiny piece.
-/

namespace Diameter.Columns

open Meter RowTable

def contribution (a : Library) (p : Ports) (l : Array Int) (i j : Nat) :=
  (read l j).out + col a p i j

def residual (a : Library) (p : Ports) (l : Array Int) (i : Nat) :=
  (lowest (fun j => ⟨contribution a p l i j,14⟩) (List.range p.size)).add (1+p.size)

variable {a : Library} {p : Ports} {l : Array Int} {n i j R U : Nat} {is : List Nat}

theorem nonempty (hp : Good a p) : List.range p.size ≠ [] :=
  fun e => by
    have m := congrArg List.length e
    rw [List.length_range,List.length_nil] at m
    exact Nat.ne_of_gt hp.1 m

theorem residual_spec (hp : Good a p) (l : Array Int) (i : Nat) (t : Int) :
    t ≤ (residual a p l i).out ↔ ∀ j, j < p.size → t ≤ contribution a p l i j := by
  simp only [residual,add_out,lowest_spec _ _ (nonempty hp),List.mem_range]

theorem residual_work (hp : Good a p) (l : Array Int) (i : Nat) :
    (residual a p l i).work ≤ 2+17*p.size := by
  have := lowest_work (g:=fun j => ⟨contribution a p l i j,14⟩) (nonempty hp)
    (fun _ _ => Nat.le_refl 14)
  rw [List.length_range] at this
  dsimp only [residual,add]
  omega

theorem residual_eq (hp : Good a p) (l : Array Int)
    (same : ∀ t, t < p.size → col a p i t = col a p j t) :
    (residual a p l i).out = (residual a p l j).out := by
  have both (t : Int) : t ≤ (residual a p l i).out ↔ t ≤ (residual a p l j).out := by
    rw [residual_spec hp,residual_spec hp]
    exact forall_congr' (fun k => forall_congr' (fun h => by
      simp only [contribution,same _ h]))
  exact Int.le_antisymm ((both _).mp (Int.le_refl _)) ((both _).mpr (Int.le_refl _))

end Diameter.Columns
