module

public import Diameter.TinyData

@[expose] public section

/-!
# Metric interfaces for tiny cliques and local tables
-/

namespace Diameter.Tiny

open Opening

variable {V : Type} {G : Graph V} {δ : V → V → Int} {d e : Data V}
  {x y : V} {c : Int} {xs : List (Data V)} {z k R : Nat}

namespace Data

def value (d : Data V) (x y : V) := (d.get x y).out

def graph (d : Data V) : Graph V :=
  fun x y c => x ∈ d.points ∧ y ∈ d.points ∧ d.value x y = c

structure Valid (G : Graph V) (d : Data V) : Prop where
  support : ∀ x ∈ d.ports, x ∈ d.points
  nonempty : ∀ x ∈ d.points, d.ports ≠ []
  sim : Simulates G d.graph id
  price : ∀ x ∈ d.points, ∀ y ∈ d.points, Shortest d.graph x y (d.value x y)

structure Size (d : Data V) (z k R : Nat) : Prop where
  points : d.points.length ≤ z
  ports : d.ports.length ≤ k
  bound : ∀ x ∈ d.points, ∀ y ∈ d.points, d.value x y ≤ (R : Int)
  read : ∀ x y, (d.get x y).work ≤ 8+12*z

theorem loop (ok : Valid G d) (pos : ∀ x y c, G x y c → 0 ≤ c) (a : x ∈ d.points) :
    d.value x x = 0 := by
  obtain ⟨w,p,u⟩ := ok.sim x x _ ⟨a,a,rfl⟩
  exact Int.le_antisymm ((ok.price x a x a).2 _ (.nil _)) (Int.le_trans (p.nonnegative pos) u)

theorem either (q : Walk d.graph x y c) : (x = y ∧ c = 0) ∨ (x ∈ d.points ∧ y ∈ d.points) := by
  induction q with
  | nil => exact .inl ⟨rfl,rfl⟩
  | step e _ ih =>
    right
    refine ⟨e.1,?_⟩
    rcases ih with ⟨rfl,_⟩|v
    · exact e.2.1
    exact v.2

end Data

def overlay (xs : List (Data V)) : Graph V := fun x y c => ∃ d ∈ xs, d.graph x y c

def terminal (xs : List (Data V)) (x : V) := ∃ d ∈ xs, x ∈ d.ports

structure World (G : Graph V) (xs : List (Data V)) : Prop where
  valid : ∀ d ∈ xs, Data.Valid G d
  cover : ∀ x, ∃ d ∈ xs, x ∈ d.points
  lift : Simulates (overlay xs) G id
  apart : ∀ d ∈ xs, ∀ e ∈ xs, ∀ x ∈ d.points, x ∈ e.points → x ∉ d.ports → d = e

namespace World

variable (a : World G xs)
include a

theorem sides (i : d ∈ xs) (m : x ∈ d.points) (p : terminal xs x) : x ∈ d.ports := by
  obtain ⟨e,j,n⟩ := p
  by_cases h : x ∈ d.ports
  · exact h
  rwa [a.apart d i e j x m ((a.valid _ j).support _ n) h]

theorem lowers : Simulates G (overlay xs) id := by
  rintro x y c ⟨d,i,g⟩
  exact (a.valid _ i).sim x y c g

theorem metric (dist : Realizes G δ) : Realizes (overlay xs) δ := by
  intro x y
  have best (c) (q : Walk (overlay xs) x y c) : δ x y ≤ c := by
    obtain ⟨b,w,le⟩ := q.project a.lowers
    exact Int.le_trans ((dist x y).2 _ w) le
  obtain ⟨b,q,t⟩ := (dist x y).1.project a.lift
  have eq := Int.le_antisymm (best b q) t
  exact ⟨eq.symm ▸ q,best⟩

theorem nonneg (pos : ∀ x y c, G x y c → 0 ≤ c) :
    ∀ x y c, overlay xs x y c → 0 ≤ c := by
  intro x y c e
  obtain ⟨b,p,le⟩ := a.lowers _ _ _ e
  exact Int.le_trans (p.nonnegative pos) le

theorem same (i : d ∈ xs) (j : e ∈ xs) (l : x ∈ d.points) (r : x ∈ e.points)
    (free : ¬terminal xs x) : d = e :=
  a.apart _ i _ j x l r (fun p => free ⟨_,i,p⟩)

def region (i : d ∈ xs) : Region (overlay xs) d.graph where
  inside x := x ∈ d.points
  port x := x ∈ d.ports
  sub _ _ _ q := ⟨_,i,q⟩
  closed x y c q m t := by
    obtain ⟨e,j,w⟩ := q
    obtain rfl := a.apart _ i _ j _ m w.2.1 t
    exact ⟨w.1,w⟩

def reverseRegion (i : d ∈ xs) : Region (rev (overlay xs)) (rev d.graph) where
  inside x := x ∈ d.points
  port x := x ∈ d.ports
  sub _ _ _ q := ⟨_,i,q⟩
  closed x y c q m t := by
    obtain ⟨e,j,w⟩ := q
    obtain rfl := a.apart _ i _ j _ m w.1 t
    exact ⟨w.2.1,w⟩

abbrev At (xs : List (Data V)) := {d // d ∈ xs}
def clique (d : At xs) := rev d.val.graph

def division : Division (rev (overlay xs)) (clique (xs:=xs)) where
  port := terminal xs
  sub d _ _ _ q := ⟨_,d.property,q⟩
  cover _ _ _ q := by
    obtain ⟨d,i,g⟩ := q
    exact ⟨⟨d,i⟩,g⟩
  same d e _ _ _ _ _ q p free := Subtype.ext
    (a.same d.property e.property q.1 p.2.1 free)

end World
end Diameter.Tiny
