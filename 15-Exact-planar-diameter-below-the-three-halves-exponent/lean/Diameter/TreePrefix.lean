module

public import Diameter.FourSites

@[expose] public section

/-!
# The first departure from the root color

This argument uses the tree path from the source of the first color.
No hypothesis about the order of the two other colors is needed.
-/

namespace Diameter.Polygon

open Planar.QCircuit

variable {V D : Type} {A : Layout V D} {t : A.Tree} [DecidableEq V]
  {col : V → Tint} {x y : V} {i j : Nat}

structure Initial (t : A.Tree) (col : V → Tint) : Prop where
  first : col t.root = .a
  closed : ∀ v, v ≠ t.root → col v = .a → col (t.parent v) = .a

def token (i : Tint) : Int := if i = .b then 1 else 0

def Cutoff (t : A.Tree) (col : V → Tint) (x : V) (r : Nat) :=
  0 < r ∧ r ≤ t.depth x + 1 ∧
    (∀ v, t.Under v x → (col v = .a ↔ t.depth v < r)) ∧
    (r = t.depth x + 1 → treeSum t (signal A col) x = 0) ∧
    (∀ v, t.Under v x → t.depth v = r → treeSum t (signal A col) x = token (col v))

theorem initial_path (h : Initial t col) (x : V) (start : col x = .a) :
    (∀ v, t.Under v x → col v = .a) ∧ treeSum t (signal A col) x = 0 := by
  constructor
  · intro v u
    induction u with
    | self => exact start
    | child y ne _ ih => exact ih (h.closed _ ne start)
  by_cases root : x = t.root
  · rw [treeSum,dite_eq_left root]
  have stay := h.closed x root start
  have prev := (initial_path h (t.parent x) stay).2
  rw [treeSum,dite_eq_right root,prev]
  unfold signal
  rw [t.origin,start,show col (A.End (t.pick x)) = .a from stay,Tint.still,Int.sub_zero]
termination_by t.depth x
decreasing_by exact t.less root

theorem cutoff (h : Initial t col) (x : V) : ∃ r, Cutoff t col x r := by
  by_cases start : col x = .a
  · obtain ⟨all,z⟩ := initial_path h x start
    exact ⟨t.depth x + 1,by omega,by omega,
      fun v hv => ⟨fun _ => Nat.lt_succ_of_le hv.le,fun _ => all v hv⟩,
      fun _ => z,fun v hv eq => by have := hv.le; omega⟩
  have ne : x ≠ t.root := fun e => start (e ▸ h.first)
  have inc : t.depth x = t.depth (t.parent x) + 1 := t.rise x ne
  have step : treeSum t (signal A col) x =
      treeSum t (signal A col) (t.parent x) - Tint.jump (col x) (col (t.parent x)) := by
    rw [treeSum,dite_eq_right ne]
    simp only [signal,t.origin,Layout.Tree.parent]
  by_cases just : col (t.parent x) = .a
  · obtain ⟨all,z⟩ := initial_path h _ just
    refine ⟨t.depth x,by omega,by omega,?_,by intro e; omega,?_⟩
    · intro v hv
      by_cases eq : v = x
      · subst v; simp [start]
      exact ⟨fun _ => hv.lt eq,fun _ => all _ (hv.above eq).2⟩
    intro v hv eq
    have id := hv.same (Layout.Tree.Under.self (a:=t) (x:=x)) eq
    subst v
    rw [step,z,just]
    cases e : col x <;> simp_all [Tint.jump,token]
  obtain ⟨r,pos,le,all,_,value⟩ := cutoff h (t.parent x)
  have bound : r ≤ t.depth (t.parent x) := by
    exact Nat.le_of_not_gt (fun u => just ((all _ .self).mpr u))
  have still : Tint.jump (col x) (col (t.parent x)) = 0 := by
    cases e : col x <;> cases g : col (t.parent x) <;> simp_all [Tint.jump]
  refine ⟨r,pos,by omega,?_,by intro e; omega,?_⟩
  · intro v hv
    by_cases eq : v = x
    · subst v; exact ⟨fun bad => (start bad).elim,fun _ => by omega⟩
    exact all v (hv.above eq).2
  intro v hv eq
  have ne' : v ≠ x := by intro same; subst v; omega
  rw [step,still,Int.sub_zero]
  exact value v (hv.above ne').2 eq
termination_by t.depth x
decreasing_by exact t.less ne

end Diameter.Polygon
