module

public import Diameter.LocalPairs

@[expose] public section

/-!
# A direct array for finding the block straddling a cut

At a cut below the length use the owner of the column immediately
to the right. At the final cut no block can straddle it.
-/

namespace Diameter.Cuts.Frame

open Fan Meter Planar.QCircuit Envelope Names

variable {b n m R k : Nat} {X U : Type} {d : Cuts b n} {c : Cuts b m}
  {w : U → Fin b → Int} {l : Sheets X n} {t : Sheets U n}
  {r : Deck X} (a : Frame c d) (i : Fin m)

def menuItem (t : Sheets U n) (y : Nat) : Meter (Block × Nat) :=
  let j := a.small.owner (c.after i y)
  if y < c.rest i ∧ a.parent j ≠ i then ⟨(piece c d i j,(t j).count),18⟩
  else ⟨(default,0),18⟩

def shared (t : Sheets U n) (r : Deck X) (k : Nat) : Meter Shared :=
  let q := tabulate (c.rest i+1) (a.menuItem i t)
  ⟨⟨c.stop i,k,c.rest i,k,k,q.out,r.pairs⟩,q.work+2⟩

def sharedCost (b : Nat) := 1+21*(b+1)+2

theorem shared_work (t : Sheets U n) (r : Deck X) (k : Nat) :
    (a.shared i t r k).work ≤ sharedCost b := by
  apply Nat.add_le_add_right
  have h (y : Nat) (_ : y < c.rest i+1) : (a.menuItem i t y).work ≤ 18 := by
    unfold menuItem
    dsimp only
    split <;> exact Nat.le_refl _
  apply Nat.le_trans (tabulate_work h)
  have := c.arity i
  omega

theorem read_item {y : Nat} (t : Sheets U n) (r : Deck X) (k : Nat) (hy : y ≤ c.rest i) :
    (read (a.shared i t r k).out.catalogue y).out = (a.menuItem i t y).out :=
  tabulate_read (Nat.lt_succ_of_le hy)

theorem shared_spec {B : Book} (snd : B.Sound) (room : 2*b ≤ 2^k)
    (right : Full d w R t) (q : Ready d l t r) :
    Shared.Tables (a.shared i t r k).out B (vectors d l t).out (a.admissible i t) R where
  sound := snd
  positions := by
    change c.stop i + c.rest i ≤ 2^k
    have := c.extents i;omega
  tables := q.built
  width := by
    rintro _ ⟨j,ne,rfl⟩
    exact ⟨(a.interval ne).1,(a.interval ne).2.1⟩
  cut := by
    rintro _ ⟨j,ne,rfl⟩ y l h
    have bound := Nat.lt_of_le_of_lt h (a.interval ne).2.1
    have own := a.small.owns.mpr (a.within ne y (Nat.le_of_lt l) h)
    rw [a.read_item i t r k (Nat.le_of_lt bound),menuItem,admissible_count]
    simp only [own,ite_eq_left (And.intro bound ne)]
  bound := by
    intro y hy
    rw [a.read_item i t r k hy,menuItem]
    dsimp only
    split
    · exact right.bound _
    exact Nat.zero_le _
  listed := by
    intro y hy j
    rw [a.read_item i t r k hy,menuItem]
    dsimp only
    split
    next h =>
      intro low
      refine ⟨⟨_,h.2,rfl⟩,?_⟩
      rwa [admissible_count]
    exact fun bad => False.elim (Nat.not_lt_zero _ bad)

end Diameter.Cuts.Frame
