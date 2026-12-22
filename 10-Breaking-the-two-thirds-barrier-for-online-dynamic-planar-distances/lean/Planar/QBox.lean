module
public import Planar.QFields
public import Planar.QBlock
public import Planar.QMerge

@[expose] public section

namespace Planar.QBox
open Planar.QCircuit Planar.QCircuit.Layout Planar.QOrder Planar.Credit
open scoped Classical

structure Box where
  rows : List Nat
  cols : List Nat

abbrev Plane := Nat → Nat → Nat → Nat → Prop

def Box.dim (r : Box) := r.rows.length+r.cols.length

def Box.holds (r : Box) (x y : Nat) := x ∈ r.rows ∧ y ∈ r.cols

def Box.safe (r : Box) (p : Plane) :=
  ∀ i ∈ r.rows, ∀ j ∈ r.rows, i < j → ∀ k ∈ r.cols, ∀ l ∈ r.cols, k < l → p i j k l

structure Cover (X Y : List Nat) (p : Plane) (R : List Box) : Prop where
  inside : ∀ r ∈ R, r.rows ⊆ X ∧ r.cols ⊆ Y
  complete : ∀ x ∈ X, ∀ y ∈ Y, ∃ r ∈ R, r.holds x y
  safe : ∀ r ∈ R, r.safe p

def weight (R : List Box) := total Box.dim R

variable {X Y L R : List Nat} {p : Plane} {i j k l m n r : Nat}

noncomputable def left (xs : List Nat) (r : Nat) := part xs (low id r)
noncomputable def right (xs : List Nat) (r : Nat) := part xs (opp (low id r))

theorem inside_left : left X r ⊆ X := part_sub _
theorem inside_right : right X r ⊆ X := part_sub _

theorem sides (h : i ∈ X) (r : Nat) : i ∈ left X r ∨ i ∈ right X r := by
  by_cases a : low id r i
  · exact .inl (mem_part.mpr ⟨h,a⟩)
  · exact .inr (mem_part.mpr ⟨h,a⟩)

theorem sum_length (X : List Nat) (r : Nat) : (left X r).length + (right X r).length = X.length :=
  part_len ..

theorem start_end (a : Block X id (r+1)) (x : i ∈ left X r) (y : j ∈ right X r) :
    i < j := a.before x y

theorem terminal (h : Block X id 0) (a : i ∈ X) (b : j ∈ X) : i = j := by
  simpa [bucket] using h i a j b

theorem left_block (h : Block X id (r+1)) : Block (left X r) id r := h.half (.inl rfl)
theorem right_block (h : Block X id (r+1)) : Block (right X r) id r := h.half (.inr rfl)

def Before (X Y : List Nat) := ∀ i ∈ X, ∀ j ∈ Y, i < j

def Diagonal (p : Plane) (X : List Nat) :=
  ∀ i ∈ X, ∀ j ∈ X, i < j → ∀ k ∈ X, ∀ l ∈ X, k < l → j < k ∨ l < i → p i j k l

noncomputable def halves : Nat → List Nat → List Box
  | 0, X => [⟨X,X⟩]
  | r+1,X =>
    if X = [] then [] else
    ⟨left X r,right X r⟩ :: ⟨right X r,left X r⟩ ::
      (halves r (left X r) ++ halves r (right X r))

theorem Diagonal.sub (h : Diagonal p X) (s : Y ⊆ X) : Diagonal p Y :=
  fun i a j b e k c l d f => h i (s a) j (s b) e k (s c) l (s d) f

theorem halves_cover (a : Block X id r) (b : Diagonal p X) : Cover X X p (halves r X) := by
  induction r generalizing X with
  | zero =>
    rw [halves]
    refine ⟨?_,fun _ u _ v => ⟨_,List.mem_cons_self,u,v⟩,?_⟩
    · intro q t
      obtain rfl := List.mem_singleton.mp t
      exact ⟨List.Subset.refl _,List.Subset.refl _⟩
    · intro q t
      obtain rfl := List.mem_singleton.mp t
      exact fun i x j y e => False.elim (Nat.ne_of_lt e (terminal a x y))
  | succ r ih =>
    rw [halves]
    split
    · rename_i h;subst X;constructor <;> simp
    have t := ih (left_block a) (b.sub inside_left)
    have u := ih (right_block a) (b.sub inside_right)
    constructor
    · intro z h
      simp only [List.mem_cons,List.mem_append] at h
      rcases h with rfl|rfl|x|y
      · exact ⟨inside_left,inside_right⟩
      · exact ⟨inside_right,inside_left⟩
      · exact ⟨List.Subset.trans (t.inside _ x).1 inside_left,
          List.Subset.trans (t.inside _ x).2 inside_left⟩
      · exact ⟨List.Subset.trans (u.inside _ y).1 inside_right,
          List.Subset.trans (u.inside _ y).2 inside_right⟩
    · intro i x j y
      rcases sides x r with l|l <;> rcases sides y r with k|k
      · obtain ⟨z,m,h⟩ := t.complete _ l _ k
        exact ⟨z,by simp [m],h⟩
      · exact ⟨_,List.mem_cons_self,l,k⟩
      · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,l,k⟩
      · obtain ⟨z,m,h⟩ := u.complete _ l _ k
        exact ⟨z,by simp [m],h⟩
    · intro z h
      simp only [List.mem_cons,List.mem_append] at h
      rcases h with rfl|rfl|x|y
      · exact fun _ i _ j v _ k _ l q =>
          b _ (inside_left i) _ (inside_left j) v _ (inside_right k) _ (inside_right l) q
            (.inl (start_end a j k))
      · exact fun _ i _ j v _ k _ l q =>
          b _ (inside_right i) _ (inside_right j) v _ (inside_left k) _ (inside_left l) q
            (.inr (start_end a l i))
      · exact t.safe _ x
      · exact u.safe _ y

theorem halves_weight (r : Nat) (X : List Nat) : weight (halves r X) ≤ (r+1)*(2*X.length) := by
  induction r generalizing X with
  | zero => simp [halves,weight,total,Box.dim];omega
  | succ r ih =>
    rw [halves]
    split
    · exact Nat.zero_le _
    have m := Nat.add_le_add (ih (left X r)) (ih (right X r))
    rw [←Nat.mul_add,←Nat.mul_add,sum_length] at m
    unfold weight at *
    rw [total,total,QPiece.total_append,Nat.succ_mul (r+1)]
    dsimp only [Box.dim]
    have := sum_length X r
    omega

end Planar.QBox
