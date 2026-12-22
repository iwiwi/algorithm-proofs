module
public import Reach.Hierarchy
public import Reach.LoadArcs
public import Reach.Online

@[expose] public section

/-! A query description uses opened stars and connecting arcs directly.
Every unopened sibling has a hierarchy proof. No reachability condition
or search result is part of the description. -/
namespace Reach.Ribbons
open Flux Words Signs Contours Sparse

structure Frontier (V E I : Type) where
  repr : V → Nat
  home : Nat → V
  direct : List Arc
  indices : List I
  piece : I → Record E
  support : I → PredV Nat
  shared : PredV Nat

variable {I V E : Type} (f : Frontier V E I) (l : I → List Arc)

def physicalPart : Option I → Rel Nat
  | none => plain (graph f.direct)
  | some i => (f.piece i).D

def summaryPart : Option I → Rel Nat
  | none => plain (graph f.direct)
  | some i => plain (graph (l i))

def extend (a : I → PredV Nat) (u : PredV Nat) : Option I → PredV Nat
  | none => u
  | some i => a i

def batch := f.direct ++ f.indices.flatMap l

def view : Online.View V :=
  ⟨Nat,Option I,inferInstance,f.repr,f.home,f.shared,physicalPart f,summaryPart f l,
    extend f.support f.shared,extend (fun i => cells (f.piece i)) f.shared,
    (Sparse.load (batch f l)).adj,(Sparse.load (batch f l)).used⟩

def allot (d : Record E) := budget d.size
def cost := f.direct.length + (f.indices.map (fun i => allot (f.piece i))).sum

structure Layout (p : Ends Nat E) (G : Rel V) (x y : V) : Prop where
  graph : Reach.Expansion G (join (physicalPart f)) f.repr f.home
  actual : supports (plain (Contours.graph f.direct)) f.shared
  parts : ∀ i, supports (f.piece i).D (f.support i)
  distinct : apart f.support f.shared
  privateParts : separateSpaces f.piece
  free : ∀ i z, f.shared z → z < (f.piece i).base
  sharedHere : ∀ i z, (f.piece i).T z → f.shared z
  inPiece : ∀ i z, f.shared z → f.support i z → (f.piece i).T z
  first : f.shared (f.repr x)
  last : f.shared (f.repr y)
  names : ∀ i, i ∈ f.indices
  decomposed : ∀ i, Built p (f.piece i)

theorem covered {P : Option I → Rel Nat} {A : I → PredV Nat} {T : PredV Nat}
    (d : supports (P none) T) (w : ∀ i, supports (P (some i)) (A i))
    (split : apart A T) : Cover P (extend A T) T := by
  constructor
  · rintro (_|i)
    · exact d
    · exact w i
  · rintro (_|i) (_|j) x a b
    · exact .inl rfl
    · exact .inr a
    · exact .inr b
    · exact (split _ _ x a b).imp_left (congrArg _)

theorem join_list (names : ∀ i, i ∈ f.indices) :
    plain (graph (batch f l)) = join (summaryPart f l) := by
  funext x y
  apply propext
  constructor
  · intro e
    obtain ⟨a,m⟩ := proj.mp e
    rcases List.mem_append.mp m with hit|hit
    · exact ⟨none,proj.mpr ⟨a,hit⟩⟩
    obtain ⟨i,_,arc⟩ := List.mem_flatMap.mp hit
    exact ⟨some i,proj.mpr ⟨a,arc⟩⟩
  · rintro ⟨_|i,e⟩
    · obtain ⟨a,m⟩ := proj.mp e
      exact proj.mpr ⟨a,List.mem_append.mpr (.inl m)⟩
    obtain ⟨a,m⟩ := proj.mp e
    exact proj.mpr ⟨a,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,names _,m⟩))⟩

variable {p : Ends Nat E} {G : Rel V} {x y : V}

theorem charged (all : ∀ i, Holds p (f.piece i) (l i)) :
    (batch f l).length ≤ cost f := by
  rw [batch,cost,List.length_append]
  apply Nat.add_le_add_left
  generalize f.indices = h
  induction h with
  | nil => simp
  | cons i h ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (all i).length ih

theorem valid_view (plan : Layout f p G x y) (all : ∀ i, Holds p (f.piece i) (l i)) :
    (view f l).Valid G x y := by
  apply Online.View.Valid.mk
  · exact plan.graph
  · exact covered (P := physicalPart f) plan.actual plan.parts plan.distinct
  · exact covered (P := summaryPart f l) plan.actual (fun i => plain_uses (inventory (all i)))
      (private_areas plan.privateParts plan.sharedHere)
  · rintro (_|i) a b h k
    · exact Iff.rfl
    obtain ⟨P,z,rep,_,cert,_⟩ := (all i).real
    have usedP : uses P (f.support i) := use_plain (rep.symm ▸ plan.parts i)
    have w := enlarge cert usedP (inventory (all i)) (plan.inPiece i) (by
      intro v m t
      exact t.resolve_right (fun k => Nat.not_lt_of_le k.1 (plan.free i _ m)))
    have good := w.proj a b h k
    rw [rep] at good
    exact good
  · exact plan.first
  · exact plan.last
  · exact (Sparse.edges _).trans (join_list f l plan.names)
  · exact fun v => ((Sparse.valid _).2 v).mpr

theorem answer (plan : Layout f p G x y) (all : ∀ i, Holds p (f.piece i) (l i)) :
    let m := batch f l
    let s := Sparse.run m (f.repr x)
    m.length ≤ cost f ∧ (Sparse.load m).pushes + s.spent ≤ 1 + 4 * cost f ∧
      (s.seen (f.repr y) = true ↔ Path G x y) := by
  have bound := charged f l all
  have le := (Sparse.checked (batch f l) (f.repr x)).1
  exact ⟨bound,by omega,(Online.View.correct _ (valid_view f l plan all)).2⟩

theorem prepare [DecidableEq E] (plan : Layout f p G x y) :
    ∃ l, (∀ i, Holds p (f.piece i) (l i)) ∧
      (view f l).Valid G x y ∧ (view f l).scan ≤ 1 + 2 * cost f := by
  let l i := Classical.choose (realize (plan.decomposed i))
  have ok (i) : Holds p (f.piece i) (l i) := Classical.choose_spec (realize (plan.decomposed i))
  refine ⟨l,ok,valid_view f l plan ok,?_⟩
  change 1 + 2*Search.left _ _ _ ≤ _
  have d := charged f l ok
  have j := (Sparse.charge (batch f l)).2
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq j) d)) _

end Reach.Ribbons
