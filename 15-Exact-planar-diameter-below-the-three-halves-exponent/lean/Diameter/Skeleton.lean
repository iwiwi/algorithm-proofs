module

public import Diameter.SeedArray

@[expose] public section

/-!
# Fixed arcs, variable prices

Construct the incidence array on the common cliques followed by
unit seed arcs. The endpoint test and hence every list stays valid
when those last prices are replaced. The common blocks are copied
by reference, with a charge for each reference.
-/

namespace Diameter.Search.SeedArray

open Meter Engine

def stem (n : Nat) (cost : Nat → Int) (i : Nat) : Block := [⟨n,i,cost i⟩]

def extend (a : Array Block) (n : Nat) (cost : Nat → Int) :=
  a ++ ((List.range n).map (stem n cost)).toArray

def skeleton (a : Array Block) (n : Nat) := extend a n (fun _ => 1)

variable {n h i j : Nat} {a : Array Block} {cost : Nat → Int} {jobs : Jobs}

@[simp] theorem extend_size (a : Array Block) (n : Nat) (c : Nat → Int) :
    (extend a n c).size = a.size+n := by simp [extend]

theorem front (hi : i < a.size) (n : Nat) (c : Nat → Int) :
    load (extend a n c) i = load a i := by
  unfold extend load Meter.read
  rw [Array.getElem?_append_left hi]

theorem back (hi : a.size ≤ i) (n : Nat) (c : Nat → Int) :
    load (extend a n c) i = if i-a.size < n then stem n c (i-a.size) else [] := by
  unfold extend load Meter.read
  rw [Array.getElem?_append_right hi]
  split
  next h => simp [h]
  next h => simp [h]; rfl

theorem same (a : Array Block) (n : Nat) (cost : Nat → Int) (i v : Nat) :
    Touch (load (skeleton a n) i) v ↔ Touch (load (extend a n cost) i) v := by
  unfold skeleton
  by_cases e : i < a.size
  · rw [front e,front e]
  rw [back (Nat.le_of_not_gt e),back (Nat.le_of_not_gt e)]
  split <;> simp [stem,Touch]

theorem indexed (index : Indexed (load (skeleton a n)) jobs h n)
    (cost : Nat → Int) : Indexed (load (extend a n cost)) jobs h n where
  cap i e m := by
    have t : Touch (load (extend a n cost) i) e.src := ⟨_,m,.inl rfl⟩
    obtain ⟨x,k,_⟩ := (same a n cost _ _).mpr t
    exact index.cap i x k
  index v hv j := (index.index _ hv _).trans (same a n cost _ _)
  once := index.once

theorem valid (good : Incidence.valid n a) (c : Nat → Int) :
    Incidence.valid n (extend a n c) := by
  intro i e m
  by_cases k : i < a.size
  · rw [front k] at m
    exact good _ _ m
  rw [back (Nat.le_of_not_gt k)] at m
  split at m
  next yes =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨Nat.le_refl _,Nat.le_of_lt yes⟩
  next => contradiction

theorem size (a : Array Block) (n : Nat) (cost : Nat → Int) :
    Incidence.arcs (extend a n cost).toList = Incidence.arcs a.toList+n := by
  have add (l r : List Block) : Incidence.arcs (l++r) = Incidence.arcs l+Incidence.arcs r := by
    induction l <;> simp [Incidence.arcs, *,Nat.add_assoc]
  have one (l : List Nat) : Incidence.arcs (l.map (stem n cost)) = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,Incidence.arcs,ih,List.length_cons]
      simp [stem,Nat.add_comm]
  simp [extend,add,one]

theorem outside {i : Nat} (h : a.size ≤ i) : load a i = [] := by
  unfold load Meter.read
  rw [Array.getElem?_eq_none h]
  rfl

variable {V I : Type} {G : Graph V} {H : I → Graph V} {z : Division G H}
  {Q : Diameter.Quotient z n}

theorem graph (fixed : relation (load a) = Q.fixed) (cost : Nat → Int) :
    relation (load (extend a n cost)) = Q.seeded cost := by
  funext u v t
  apply propext
  constructor
  · rintro ⟨j,m⟩
    by_cases h : j < a.size
    · left
      rw [←fixed]
      rw [front h] at m
      exact ⟨j,m⟩
    rw [back (Nat.le_of_not_gt h)] at m
    split at m
    next e =>
      obtain ⟨u',v',t'⟩ := Arc.mk.inj (List.mem_singleton.mp m)
      exact .inr ⟨u',v' ▸ e,by rw [v',t']⟩
    next => contradiction
  · rintro (e|⟨rfl,h,rfl⟩)
    · rw [←fixed] at e
      obtain ⟨j,m⟩ := e
      by_cases low : j < a.size
      · exact ⟨j,by rw [front low]; exact m⟩
      rw [outside (Nat.le_of_not_gt low)] at m
      contradiction
    refine ⟨a.size+v,?_⟩
    rw [back (by omega),Nat.add_sub_cancel_left,ite_eq_left h]
    exact List.mem_singleton_self _

end Diameter.Search.SeedArray
