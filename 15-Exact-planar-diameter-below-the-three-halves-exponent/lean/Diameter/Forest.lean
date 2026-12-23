module

public import Diameter.Refine

@[expose] public section

namespace Diameter.Carve

open Planar.QCircuit

variable {X Y : Type} {G : Layout X Y} {u : Patch G} {k r L f d : Nat}
  {xs ys : List (Patch G)}

structure Group (G : Layout X Y) where
  parent : Patch G
  children : List (Patch G)

abbrev Layer (G : Layout X Y) := List (Group G)

def parents (g : Layer G) := g.map Group.parent
def children (g : Layer G) := g.flatMap Group.children

def Refines (r L d f : Nat) (g : Layer G) :=
  ∀ a ∈ g, Divided r L d f a.parent a.children

variable {g : Layer G}

theorem Refines.cons {a : Group G} (a0 : Divided r L d f a.parent a.children)
    (tail : Refines r L d f g) : Refines r L d f (a::g) := by
  intro b mb
  rcases List.mem_cons.mp mb with rfl|p
  · exact a0
  exact tail _ p

theorem Refines.inheritAll (q : Refines r L d f g) (a : Family u (parents g)) :
    Family u (children g) := by
  have parent (v : Group G) (m : v ∈ g) : v.parent ∈ parents g :=
    List.mem_map.mpr ⟨_,m,rfl⟩
  constructor
  · intro t p
    obtain ⟨v,m,h⟩ := List.mem_flatMap.mp p
    exact (q v m).members.passes (a.nested _ (parent v m)) h
  · intro t p
    obtain ⟨v,m,h⟩ := List.mem_flatMap.mp p
    exact (q v m).members.pushes (a.inherit_marks _ (parent v m)) h
  · intro x h
    obtain ⟨v,m,p⟩ := a.vertices x h
    obtain ⟨v,nv,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,i,e⟩ := (q v nv).members.vertices x p
    exact ⟨z,List.mem_flatMap.mpr ⟨v,nv,i⟩,e⟩
  · intro x h
    obtain ⟨v,m,p⟩ := a.darts x h
    obtain ⟨v,nv,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,i,e⟩ := (q v nv).members.darts x p
    exact ⟨z,List.mem_flatMap.mpr ⟨v,nv,i⟩,e⟩
  have t := a.separate
  clear parent a
  induction g with
  | nil => simp [children]
  | cons x g ih =>
    have tail : Refines r L d f g := fun y p => q _ (List.mem_cons_of_mem _ p)
    have h := (q x (List.mem_cons_self ..)).members
    obtain ⟨p,m⟩ := List.pairwise_cons.mp t
    refine List.pairwise_append.mpr ⟨h.separate,ih tail m,?_⟩
    intro z hz y hy
    obtain ⟨v,i,j⟩ := List.mem_flatMap.mp hy
    exact h.cross (tail v i).members (p _ (List.mem_map.mpr ⟨v,i,rfl⟩)) z hz y j

theorem Refines.bounds (q : Refines r L d f g) :
    sumOf (credit r L (d+f)) (children g) ≤ sumOf (credit r L d) (parents g) ∧
    r*(children g).length ≤ r*(parents g).length+f*sumOf (credit r L d) (parents g) := by
  induction g with
  | nil => simp [children,parents]
  | cons a g ih =>
    obtain ⟨h,k⟩ := ih (fun v m => q _ (List.mem_cons_of_mem _ m))
    have p := q a (List.mem_cons_self ..)
    constructor
    · change sumOf _ (a.children++children g) ≤ sumOf _ (a.parent::parents g)
      rw [sumOf_append,sumOf_cons]; exact Nat.add_le_add p.spent h
    change r*(a.children++children g).length ≤ r*(a.parent::parents g).length+
      f*sumOf _ (a.parent::parents g)
    rw [List.length_append,List.length_cons,sumOf_cons,Nat.mul_succ,Nat.mul_add,Nat.mul_add]
    have := p.count
    omega

def build (r L k : Nat) : List (Patch G) → Meter (Layer G × List (Patch G))
  | [] => ⟨([],[]),1⟩
  | u::us =>
    let x := refineAt r L k (height k) u
    let t := build r L k us
    ⟨(⟨u,x.out⟩::t.out.1,x.out++t.out.2),x.work+t.work+2*x.out.length+6⟩

def layerRate (k : Nat) := height k * rate k+8

def Room (k : Nat) (xs : List (Patch G)) := ∀ u ∈ xs, 7*u.p.h+2 < 2^k

theorem build_spec (s : Scale r L) (q : Room k xs) (a : 1024*(d+height k) < L) :
    let z := build r L k xs
    parents z.out.1 = xs ∧ children z.out.1 = z.out.2 ∧ Refines r L d (height k) z.out.1 ∧
    Room k z.out.2 ∧ z.work ≤ 1+layerRate k * sumOf (credit r L d) xs := by
  induction xs with
  | nil =>
    exact ⟨rfl,rfl,fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim,
      Nat.le_add_right ..⟩
  | cons x xs ih =>
    have t := q x (List.mem_cons_self ..)
    obtain ⟨e1,e2,f,m,p⟩ := ih (fun v h => q _ (List.mem_cons_of_mem _ h))
    obtain ⟨b,c⟩ := refine_spec s t a (initial t)
    rw [build]
    refine ⟨congrArg (List.cons x) e1,congrArg (List.append _) e2,
      Refines.cons b f,?_,?_⟩
    · intro v h
      rcases List.mem_append.mp h with l|r
      · have := (b.target v l).2.1; omega
      exact m v r
    have := b.len a
    have := credit_pos (r:=r) (d:=d) (L:=L) (u:=x) (by omega)
    dsimp only
    rw [sumOf_cons,Nat.mul_add,show layerRate k*credit r L d x =
      height k*(rate k*credit r L d x)+8*credit r L d x by
        rw [layerRate,Nat.add_mul,Nat.mul_assoc]]
    omega

end Diameter.Carve
