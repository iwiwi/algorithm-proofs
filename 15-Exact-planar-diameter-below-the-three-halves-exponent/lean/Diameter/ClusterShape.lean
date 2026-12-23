module

public import Diameter.Cluster

@[expose] public section

/-!
# Invariants of the dual search index

A row can be isolated by an antisymmetric test signal. This concise
algebraic invariant rules out empty boundaries and degree-two loops
throughout the contraction process. The exterior, of degree one,
does not occur in the row list.
-/

namespace Diameter.Cluster

open Planar.QCircuit

structure Ports (D : Type) where
  rev : D → D
  key : D → Nat

structure Proper (P : Ports D) (h : Nat) : Prop where
  reverse : ∀ d, P.rev (P.rev d) = d
  apart : ∀ d, P.rev d ≠ d
  one : ∀ d e, P.key d = P.key e → d = e
  size : ∀ d, P.key d < 2^h

variable {D F : Type} {P : Ports D} {xs ys zs : List (Row D F)}
    {x y : Row D F} {v : D → Int} {w : D → Meter Int} {d e o : D} {h : Nat}
    {f : F}

def Balanced (P : Ports D) (v : D → Int) := ∀ d, v (P.rev d) = -v d

def Isolated (P : Ports D) (xs : List (Row D F)) :=
  ∀ x ∈ xs, ∃ v, Balanced P v ∧ mass v xs = 1 ∧ score v x ≠ 0

structure Valid (P : Ports D) (o : D) (xs : List (Row D F)) : Prop where
  bound : Bounded xs
  sparse : (darts xs).length ≤ 2 * xs.length
  unique : (darts xs).Nodup
  mate : ∀ d ∈ darts xs, P.rev d ∈ darts xs ∨ P.rev d = o
  isolate : Isolated P xs

/-- The properties of one version that matter to all subsequent queries. -/
structure State (P : Ports D) (o : D) (h : Nat) (w : D → Meter Int)
    (v : D → Int) (f : F) (xs : List (Row D F)) : Prop where
  shape : Valid P o xs
  short : Short h xs
  hit : Hits w v f xs

theorem mem_darts : d ∈ darts xs ↔ ∃ x ∈ xs, d ∈ x.rim := List.mem_flatMap

@[simp] theorem darts_cons (x : Row D F) (xs : List (Row D F)) :
    darts (x::xs) = x.rim ++ darts xs := List.flatMap_cons

@[simp] theorem darts_append (xs ys : List (Row D F)) :
    darts (xs++ys) = darts xs ++ darts ys := List.flatMap_append

theorem darts_bound (ok : Bounded xs) : (darts xs).length ≤ 3*xs.length := by
  induction xs with
  | nil => simp [darts]
  | cons x xs ih =>
    have := ok x (.head _)
    have := ih (fun y m => ok y (.tail _ m))
    rw [darts_cons,List.length_append,List.length_cons]
    omega

theorem Valid.perm (ok : Valid P o xs) (p : xs.Perm ys) : Valid P o ys := by
  have q : (darts xs).Perm (darts ys) := p.flatMap_right _
  refine ⟨fun x hx => ok.bound x (p.mem_iff.mpr hx),by rw [←q.length_eq,←p.length_eq]; exact ok.sparse,
    q.nodup_iff.mp ok.unique,fun d m => ?_,fun x m => ?_⟩
  · exact (ok.mate d (q.mem_iff.mpr m)).imp_left q.mem_iff.mp
  obtain ⟨v,h,e,t⟩ := ok.isolate x (p.mem_iff.mpr m)
  exact ⟨v,h,(mass_perm p v).symm.trans e,t⟩

theorem State.perm (ok : State P o h w v f xs) (p : xs.Perm ys) :
    State P o h w v f ys :=
  ⟨ok.shape.perm p,fun x m => ok.short x (p.mem_iff.mpr m),
    (mass_perm p v).symm.trans ok.hit.1,fun x m => ok.hit.2 x (p.mem_iff.mpr m)⟩

theorem Isolated.nonempty (ok : Isolated P xs) (m : x ∈ xs) : x.rim ≠ [] := by
  obtain ⟨v,_,_,h⟩ := ok x m
  intro e
  apply h
  rw [score,e]
  rfl

theorem Isolated.no_loop (ok : Isolated P xs) (proper : Proper P h)
    (m : x ∈ xs) (small : x.rim.length ≤ 2) (a : d ∈ x.rim) : P.rev d ∉ x.rim := by
  obtain ⟨v,sk,_,hit⟩ := ok x m
  intro b
  have ne := proper.apart d
  have zero (ds : List D) (len : ds.length ≤ 2) (l : d ∈ ds) (r : P.rev d ∈ ds) :
      add ds v = 0 := by
    match ds with
    | [] => contradiction
    | [_] => simp only [List.mem_singleton] at l r; exact (ne (r.trans l.symm)).elim
    | [i,j] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l r
      rcases l with eq|eq <;> rcases r with e|e
      · exact (ne (e.trans eq.symm)).elim
      · subst i j; rw [cons,cons,sk]; change _ + (_ + 0) = 0; omega
      · subst j i; rw [cons,cons,sk]; change _ + (_ + 0) = 0; omega
      exact (ne (e.trans eq.symm)).elim
    | _::_::_::_ => simp at len
  exact hit (zero _ small a b)

theorem unique_tail (unique : (darts (x::xs)).Nodup) :
    x.rim.Nodup ∧ (darts xs).Nodup ∧ ∀ d ∈ x.rim, d ∉ darts xs := by
  rw [darts_cons,List.nodup_append] at unique
  exact ⟨unique.1,unique.2.1,fun d h m => unique.2.2 d h d m rfl⟩

theorem one_owner (unique : (darts xs).Nodup)
    (mx : x ∈ xs) (my : y ∈ xs) (dx : d ∈ x.rim) (dy : d ∈ y.rim) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨_,u,gap⟩ := unique_tail unique
    rcases List.mem_cons.mp mx with rfl|mx' <;> rcases List.mem_cons.mp my with rfl|my'
    · rfl
    · exact (gap _ dx (mem_darts.mpr ⟨_,my',dy⟩)).elim
    · exact (gap _ dy (mem_darts.mpr ⟨_,mx',dx⟩)).elim
    exact ih u mx' my'

theorem row_nodup (unique : (darts xs).Nodup) (nonempty : ∀ z ∈ xs, z.rim ≠ []) :
    xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons z xs ih =>
    obtain ⟨_,u,gap⟩ := unique_tail unique
    refine List.nodup_cons.mpr ⟨fun m => ?_,ih u (fun x h => nonempty x (.tail _ h))⟩
    obtain ⟨d,h⟩ := List.exists_mem_of_ne_nil z.rim (nonempty _ (.head _))
    exact gap _ h (mem_darts.mpr ⟨_,m,h⟩)

end Diameter.Cluster
