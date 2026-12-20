module

public import Interval.LiveStart

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token finish)
variable {τ : Domain}


/-- The collection trigger counts actual assembly and path allocation
records. Each of those is covered by a performed step. -/
theorem compile_le (s : Input τ) (b : Batch τ) :
    (compile s b).heap ≤ 2*(compile s b).work := by simp only [compile]; omega

theorem fresh_le (w : Params) (x : Point τ) (base : Rope τ) (u v : Face τ) (yes : Bool) :
    (freshPage w x base u v yes).heap ≤ 2*(freshPage w x base u v yes).work := by
  unfold freshPage; split
  · exact compile_le _ _
  · exact Nat.zero_le _

theorem edit_le (w : Params) (x : Point τ) (old : Table τ) (base : Rope τ)
    (u v : Face τ) (y : Point τ) (yes : Bool) :
    (editPage w x old base u v y yes).heap ≤ 2*(editPage w x old base u v y yes).work := by
  unfold editPage; split
  · exact compile_le _ _
  · exact Nat.zero_le _

theorem build_le (w : Params) (z : Fence τ) (t : Tree τ) (xs : Pool τ.T) (s : Spine τ) :
    (build w z t xs s).heap ≤ 2*(build w z t xs s).work := by
  induction t generalizing z xs s with
  | empty => cases xs <;> simp [build]
  | node _ x l r il ir =>
    cases xs with
    | nil => simp [build]
    | cons i is =>
      have a := il z (lower x (i::is)) s.left
      have b := ir (some x) (upper x (i::is)) s.right
      let u := (build w z l (lower x (i::is)) s.left).patch
      let v := (build w (some x) r (upper x (i::is)) s.right).patch
      have := fresh_le w (bound z) s.top u.top v.top (combineStarts x u v).tall
      unfold u v at this
      simp only [build]
      omega

theorem relocate_le (w : Params) (z : Fence τ) (a : Path) (t : Tree τ)
    (u : Book τ) (s : Spine τ) :
    (relocate w z a t u s).heap ≤ 2*(relocate w z a t u s).work := by
  induction a generalizing z t u s with
  | nil => have := build_le w z t u.bag.jobs s; simp only [relocate]; omega
  | cons y a ih =>
    cases t with
    | empty => simp [relocate]
    | node _ x l r =>
      have := ih z l u.left s.left
      have := ih (some x) r u.right s.right
      cases y <;> simp only [relocate] <;> omega

theorem reframe_le (w : Params) (a : Path) (t : Tree τ) (s : Frames τ) :
    (reframe w a t s).heap ≤ 2*(reframe w a t s).work := by
  induction s with
  | nil => simp [reframe]
  | cons b bs ih =>
    have := relocate_le w none a t b.patch (current (reframe w a t bs).frames)
    simp only [reframe]; omega

theorem combine_le (w : Params) (z : Fence τ) (x : Token τ) (old : Book τ) (base : Spine τ)
    (l r : Book τ) (y : Point τ) {cost space : Nat} (extra : Nat) (le : space ≤ 2*cost) :
    let h := recombine w z x old base l r y cost space extra
    h.heap ≤ 2*h.work := by
  have := edit_le w (bound z) old.top.table base.top l.top r.top y (combineStarts x l r).tall
  simp only [recombine]; omega

theorem revise_le (w : Params) (z : Fence τ) (i : Job τ.T) (t : Tree τ)
    (u : Book τ) (s : Spine τ) :
    (revise w z i t u s).heap ≤ 2*(revise w z i t u s).work := by
  induction t generalizing z u s with
  | empty => simp [revise]
  | node m x l r il ir =>
    rw [revise]
    split
    · exact combine_le _ _ _ _ _ _ _ _ _ (il z u.left s.left)
    · exact combine_le _ _ _ _ _ _ _ _ _ (ir (some x) u.right s.right)

theorem pop_le (w : Params) (t : Tree τ) (i : Job τ.T) (s : Frames τ) :
    (pop w t i s).heap ≤ 2*(pop w t i s).work := by
  induction s with
  | nil => simp [pop]
  | cons b bs ih =>
    have := revise_le w none i t b.patch (current bs)
    have := revise_le w none i t b.patch (current (pop w t i bs).frames)
    rw [pop]
    dsimp only [liftDeletion]
    split <;> (try dsimp only) <;> omega

theorem push_le (w : Params) (t : Tree τ) (r : Nat) (xs : Pool τ.T) (s : Frames τ) :
    (push w t r xs s).heap ≤ 2*(push w t r xs s).work := by
  have := build_le w none t xs (current s)
  simp only [push]; omega

theorem carry_le (w : Params) (t : Tree τ) (r : Nat) (xs : Pool τ.T) (s : Frames τ) :
    (carry w t r xs s).heap ≤ 2*(carry w t r xs s).work := by
  induction s generalizing r xs with
  | nil => exact push_le _ _ _ _ _
  | cons b bs ih =>
    rw [carry]
    split
    · have := ih (r+1) (xs++b.items)
      dsimp only; omega
    exact push_le _ _ _ _ _

theorem finish_le (w : Params) (t : Tree τ) (slots : OrderedKeys.Slots τ) (xs : Pool τ.T)
    (v : Update τ) (fixed : Nat) (le : v.heap ≤ 2*v.work) :
    let h := finishStage w t slots xs v fixed
    h.heap ≤ 2*h.work := by
  have := carry_le w t 0 xs v.frames
  simp only [finishStage]; omega

theorem stage_le (w : Params) (s : Core τ) (e : Edit τ.T) :
    (stage w s e).heap ≤ 2*(stage w s e).work := by
  cases e with
  | put i => exact finish_le _ _ _ _ _ _ (reframe_le _ _ _ _)
  | del key =>
    rw [stage]
    split
    · exact Nat.zero_le _
    · exact finish_le _ _ _ _ _ _ (pop_le _ _ _ _)

end Interval.Live
