module

public import Diameter.OuterLayer

@[expose] public section

/-!
# Charging and covering an arbitrary number of intermediate levels
-/

namespace Diameter.Carve

open Planar.QCircuit Opening

variable {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {n h f k z t R N H L M r d P C A : Nat} {o : Origin G}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {g last : Layer G}
  {gs : List (Layer G)} {rs : List Nat} {root : Patch G} {xs : List (Patch G)}

theorem Chain.length (q : Chain root L M k r d xs rs gs) :
    gs.length = rs.length := by
  induction q with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

theorem endpoint (xs : List (Patch G)) (gs : List (Layer G)) (last : Layer G) :
    bottom xs (gs++[last]) = children last := by
  induction gs generalizing xs with
  | nil => rfl
  | cons w gs ih => exact ih (children w)

theorem Chain.singleton (q : Chain root L M k r d xs (rs++[z]) [last]) :
    xs = parents last := by
  cases rs with
  | nil => cases q;rfl
  | cons a rs => have := q.length;simp at this

theorem Chain.stepPairs (q : Chain root L M k r d xs (rs++[z]) (gs++[last]))
    {x y : o.Point} (e : present xs x y) :
    (∃ l ∈ gs, separate l x y) ∨ present (parents last) x y := by
  induction gs generalizing xs r d rs with
  | nil =>
    rw [Chain.singleton q] at e
    exact .inr e
  | cons g gs ih =>
    cases rs with
    | nil => have := q.length;simp at this
    | cons r rs =>
      cases q
      rename_i tail
      by_cases a : present (children g) x y
      · rcases ih tail a with ⟨l,m,t⟩|h
        · exact .inl ⟨l,List.mem_cons_of_mem _ m,t⟩
        exact .inr h
      exact .inl ⟨_,List.mem_cons_self,e,a⟩

def maxSize : Layer G → Nat
  | [] => 0
  | w::g => max w.parent.p.h (maxSize g)

theorem maxSize_le {m : Nat} (p : ∀ w ∈ g, w.parent.p.h ≤ m) : maxSize g ≤ m := by
  induction g with
  | nil => exact Nat.zero_le _
  | cons w g ih =>
    rw [maxSize]
    exact Nat.max_le.mpr ⟨p _ (List.mem_cons_self ..),ih (fun w m => p w (List.mem_cons_of_mem _ m))⟩

theorem le_maxSize {w : Group G} (m : w ∈ g) : w.parent.p.h ≤ maxSize g := by
  induction g with
  | nil => contradiction
  | cons a g ih =>
    rw [maxSize]
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def SizesAt (a : Sizes) (g : Layer G) := {a with D := maxSize g + 1}

theorem atClear {a : Sizes} (c : Clear a n h f k) (g : Layer G) :
    Clear (SizesAt a g) n h f k := ⟨c.room,c.names⟩

theorem atCosts {a : Sizes} {bonus : Reward o.Point} (c : Costs o δ bonus a ht n h) (g : Layer G) :
    Costs o δ bonus (SizesAt a g) ht n h :=
  ⟨c.metric,c.grade,c.faith,c.pos,c.bound,c.offset,c.high,c.price⟩

end Diameter.Carve
