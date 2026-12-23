module

public import Diameter.Bids
public import Diameter.Walk

@[expose] public section

/-!
# Dijkstra's invariant with bottom-up relaxation

Use one extra vertex, numbered n, as the only initial vertex. Its
outgoing arcs are the seeds, with a common positive unit added when
a seed would otherwise be zero. The worklist below is a mathematical
description of the queue invariant. It is never enumerated by a search.
-/

namespace Diameter

namespace Bid

theorem antisymm {a b : Bid} (ab : a ≤ b) (ba : b ≤ a) : a = b := by
  have z := Int.le_antisymm (cost_le ab) (cost_le ba)
  have s : a.dst = b.dst := by
    change le a b at ab
    change le b a at ba
    unfold le at ab ba
    omega
  cases a; cases b; congr

def Known (xs : List Bid) (v : Nat) := ∃ x ∈ xs, x.dst = v

@[simp] theorem known_cons (x : Bid) (xs : List Bid) (v : Nat) :
    Known (x::xs) v ↔ x.dst = v ∨ Known xs v := by simp [Known]

theorem known_append (xs ys : List Bid) (v : Nat) :
    Known (xs++ys) v ↔ Known xs v ∨ Known ys v := by simp [Known,or_and_right,exists_or]

end Bid

namespace Search

open Bid

structure Arc where
  src : Nat
  dst : Nat
  cost : Int
  deriving Inhabited, Repr, DecidableEq

abbrev Block := List Arc
abbrev Network := Nat → Block

def Touch (b : Block) (v : Nat) := ∃ e ∈ b, e.src = v ∨ e.dst = v

def Offer (b : Block) (xs : List Bid) (x : Bid) :=
  ∃ e ∈ b, ∃ y ∈ xs, e.src = y.dst ∧ ¬Known xs e.dst ∧ x = ⟨y.cost+e.cost,e.dst⟩

def relation (g : Network) : Graph Nat := fun u v w => ∃ j, Arc.mk u v w ∈ g j

def priority (d : Nat → Int) (v : Nat) : Bid := ⟨d v,v⟩

/-- The predecessor property will follow from a shortest path and
positivity, or from acyclicity of the zero arcs in the quotient. -/
structure Labels (g : Network) (n : Nat) (d : Nat → Int) : Prop where
  start : d n = 0
  positive : ∀ i, i < n → 0 < d i
  ends : ∀ j, ∀ e ∈ g j, e.src ≤ n ∧ e.dst ≤ n
  feasible : ∀ j, ∀ e ∈ g j, d e.dst ≤ d e.src + e.cost
  pred : ∀ v, v < n → ∃ j, ∃ e ∈ g j, e.dst = v ∧
    e.src ≠ v ∧ d v = d e.src + e.cost ∧ priority d e.src ≤ priority d v

variable {g : Network} {d : Nat → Int} {n i j : Nat} {b : Block} {x y : Bid}
  {xs ys zs : List Bid}

def Prefix (d : Nat → Int) (n : Nat) (xs : List Bid) :=
  (xs.map Bid.dst).Nodup ∧ Known xs n ∧
  (∀ x ∈ xs, x.dst ≤ n ∧ x.cost = d x.dst) ∧
  (∀ x ∈ xs, ∀ v, v ≤ n → ¬Known xs v → x ≤ priority d v)

theorem untouched (no : ¬Touch b x.dst) (xs : List Bid) :
    Offer b (x::xs) y ↔ Offer b xs y := by
  constructor
  · rintro ⟨e,m,t,m',l,r,rfl⟩
    rcases List.mem_cons.mp m' with rfl|h
    · exact (no ⟨e,m,.inl l⟩).elim
    exact ⟨e,m,t,h,l,fun h => r ((known_cons _ _ _).mpr (.inr h)),rfl⟩
  · rintro ⟨e,m,t,h,l,r,rfl⟩
    refine ⟨e,m,t,List.mem_cons_of_mem _ h,l,?_,rfl⟩
    rw [known_cons]
    exact fun alt => alt.elim (fun eq => no ⟨e,m,.inr eq.symm⟩) r

theorem Offer.unseen (h : Offer b xs x) : ¬ Known xs x.dst := by
  obtain ⟨e,_,_,_,_,no,rfl⟩ := h
  exact no

theorem Labels.lower (lab : Labels g n d) (ok : Prefix d n xs) (h : Offer (g j) xs x) :
    x.dst ≤ n ∧ d x.dst ≤ x.cost := by
  obtain ⟨e,m,y,m',src,_,rfl⟩ := h
  exact ⟨(lab.ends _ _ m).2,by
    have := lab.feasible j e m
    rw [src,←(ok.2.2.1 y m').2] at this
    exact this⟩

def Least (d : Nat → Int) (n : Nat) (xs : List Bid) (v : Nat) :=
  v ≤ n ∧ ¬Known xs v ∧
  ∀ k, k ≤ n → ¬Known xs k → priority d v ≤ priority d k

theorem Labels.crossing (lab : Labels g n d) (ok : Prefix d n xs) (h : Least d n xs i) :
    ∃ j, Offer (g j) xs (priority d i) := by
  have ne : i ≠ n := fun e => h.2.1 (e ▸ ok.2.1)
  obtain ⟨j,e,m,dst,s,w,lt⟩ := lab.pred i (by have := h.1; omega)
  have seen : Known xs e.src := by
    apply Classical.byContradiction
    intro no
    have eq := antisymm lt (h.2.2 e.src (lab.ends _ _ m).1 no)
    exact s (congrArg Bid.dst eq)
  obtain ⟨y,ym,src⟩ := seen
  have eq := (ok.2.2.1 y ym).2
  refine ⟨j,e,m,y,ym,src.symm,dst ▸ h.2.1,?_⟩
  rw [eq,src,dst,priority,w]

theorem Labels.chosen (lab : Labels g n d) (ok : Prefix d n xs) (h : Least d n xs i)
    {a : Option Bid} (best : Bid.Best (fun x => ∃ j, Offer (g j) xs x) a) :
    a = some (priority d i) := by
  obtain ⟨y,eq,le⟩ := best.low _ (lab.crossing ok h)
  obtain ⟨j,t⟩ := best.real _ eq
  obtain ⟨top,low⟩ := lab.lower ok t
  have u := h.2.2 y.dst top t.unseen
  have l : priority d y.dst ≤ y := by
    change Bid.le _ _
    unfold Bid.le priority
    dsimp only
    omega
  rw [eq,antisymm le (Bid.trans u l)]

theorem Prefix.extend (ok : Prefix d n xs) (h : Least d n xs i) :
    Prefix d n (priority d i::xs) := by
  refine ⟨?_,(known_cons ..).mpr (.inr ok.2.1),?_,?_⟩
  · rw [List.map_cons,List.nodup_cons]
    exact ⟨fun mem => h.2.1 (List.mem_map.mp mem),ok.1⟩
  · intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨h.1,rfl⟩
    exact ok.2.2.1 x m
  · intro x m v top no
    have no' : ¬ Known xs v := fun t => no ((known_cons ..).mpr (.inr t))
    rcases List.mem_cons.mp m with rfl|m
    · exact h.2.2 _ top no'
    exact ok.2.2.2 x m _ top no'

end Search
end Diameter
