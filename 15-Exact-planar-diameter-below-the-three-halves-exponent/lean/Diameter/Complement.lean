module

public import Diameter.DiskProfiles
public import Diameter.CellCriterion

@[expose] public section

/-!
# The linear complement of an anchor in a repeated column array

A table records the owner of every column at each scale. Deleting one
large block leaves each small block intact or removes it entirely.
-/

namespace Diameter.Cuts

open Envelope

variable {b m n : Nat} {c : Cuts b m} {d : Cuts b n}

structure Frame (c : Cuts b m) (d : Cuts b n) where
  big : Table c
  small : Table d
  part : refines d c

namespace Frame

variable (a : Frame c d) (i : Fin m) (j : Fin n)

def parent (j : Fin n) := a.big.owner (d.lo j)

theorem parent_eq {x : Fin b} (mem : d.Has x j) :
    a.big.owner x = a.parent j := inside a.part j x mem

theorem parent_mem {x : Fin b} (mem : d.Has x j) :
    c.Has x (a.parent j) := a.big.owns.mp (a.parent_eq _ mem)

theorem escape (ne : a.parent j ≠ i) :
    d.stop j ≤ (c.lo i).val ∨ c.stop i ≤ (d.lo j).val := by
  have lo := a.parent_mem j (d.has_lo _)
  have hi := (a.parent_mem j (d.has_hi _)).2
  have := d.last j
  rcases Nat.lt_or_gt_of_ne (show (a.parent j).val ≠ i.val from fun eq => ne (Fin.ext eq)) with h|h
  · left;have := c.gap _ _ h;omega
  right;exact Nat.le_trans (c.gap _ _ h) lo.1

end Frame

variable (c : Cuts b m) (i : Fin m)

def rest := b-c.len i
def past (x : Fin b) := if x.val < c.stop i then b+x.val-c.stop i else x.val-c.stop i
def after (j : Nat) : Fin b :=
  if h : c.stop i + j < b then ⟨c.stop i+j,h⟩
  else if h : c.stop i+j < 2*b then ⟨c.stop i+j-b,by omega⟩ else c.lo i

theorem extents : c.stop i + c.rest i = b+(c.lo i).val := by
  have := c.range i
  unfold rest len;omega

theorem arity : c.len i + c.rest i = b := by
  have := c.range i
  unfold rest len;omega

theorem place_after {k : Nat} (ok : k < c.rest i) :
    c.stop i + k = (c.after i k).val ∨ c.stop i + k = b+(c.after i k).val := by
  have := c.extents i
  unfold after
  split
  · exact Or.inl rfl
  rw [dite_eq_left (by omega)]
  right;dsimp only;omega

theorem after_past (x : Fin b) : c.after i (c.past i x) = x := by
  have := c.range i
  apply Fin.ext
  unfold past after
  split <;> split <;> try split
  all_goals first | omega | (dsimp only;omega)

namespace Frame

variable {c i} (a : Frame c d)

def piece (c : Cuts b m) (d : Cuts b n) (i : Fin m) (j : Fin n) : Block :=
  ⟨c.past i (d.lo j), c.past i (d.hi j), j.val⟩

variable {j : Fin n}

theorem interval (ne : a.parent j ≠ i) :
    let u := piece c d i j
    u.lo ≤ u.hi ∧ u.hi < c.rest i ∧ u.hi+1-u.lo = d.len j := by
  have := c.range i
  have := d.range j
  have := d.last j
  have := c.extents i
  rcases a.escape i j ne with l|r <;>
    dsimp only [piece,past,len] <;> split <;> split <;> omega

theorem column (ne : a.parent j ≠ i) (k : Nat)
    (l : (piece c d i j).lo ≤ k) (u : k ≤ (piece c d i j).hi) :
    k - (piece c d i j).lo < d.len j ∧
      c.after i k = d.col j (k-(piece c d i j).lo) := by
  obtain ⟨_,_,w⟩ := a.interval ne
  have t : k - (piece c d i j).lo < d.len j := by omega
  refine ⟨t,?_⟩
  have e := d.col_num j t
  suffices k = c.past i (d.col j (k-(piece c d i j).lo)) by
    exact (congrArg (c.after i) this).trans (c.after_past i _)
  have := d.last j
  have := d.range j
  have := c.range i
  generalize d.col j (k-(piece c d i j).lo) = x at e ⊢
  rcases a.escape i j ne with h|h <;>
    dsimp only [piece,past] at l u e ⊢ <;> split at l <;> split at e <;> split at u <;> split <;> omega

theorem within (ne : a.parent j ≠ i) (k : Nat)
    (l : (piece c d i j).lo ≤ k) (u : k ≤ (piece c d i j).hi) :
    d.Has (c.after i k) j := by
  rw [(a.column ne _ l u).2]
  exact d.col_mem _ _

theorem back (ne : a.parent j ≠ i) {x : Fin b} (h : d.Has x j) :
    (piece c d i j).lo ≤ c.past i x ∧ c.past i x ≤ (piece c d i j).hi := by
  have := c.range i
  have := d.last j
  unfold Has at h
  rcases a.escape i j ne with l|r <;>
    dsimp only [piece,past] <;> split <;> split <;> split <;> omega

theorem separated {j' : Fin n} (u : a.parent j ≠ i) (v : a.parent j' ≠ i) (ne : j ≠ j') :
    (piece c d i j).hi < (piece c d i j').lo ∨ (piece c d i j').hi < (piece c d i j).lo := by
  have f := (a.interval u).1
  have g := (a.interval v).1
  apply Classical.byContradiction
  intro no
  let k := max (piece c d i j).lo (piece c d i j').lo
  exact ne (d.single (a.within u k (Nat.le_max_left ..) (by unfold k;omega))
    (a.within v k (Nat.le_max_right ..) (by unfold k;omega)))

end Frame
end Diameter.Cuts
