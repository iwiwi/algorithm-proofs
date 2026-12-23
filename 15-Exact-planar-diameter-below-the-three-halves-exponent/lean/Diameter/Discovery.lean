module

public import Diameter.Finish

@[expose] public section

/-!
# Vertices discovered by a forest
-/

namespace Diameter.Strong

open Planar.QCircuit Planar.Credit

variable {V : Type} {n k : Nat} {I : Index V n} {a : V → List V}
  {s t u : Marks} {xs ys zs : List V} {x y : V} {j : Nat}

def Reach (a : V → List V) (x y : V) :=
  ∀ P : V → Prop, P x → (∀ u, P u → ∀ v ∈ a u, P v) → P y

theorem Reach.id (x : V) : Reach a x x := fun _ p _ => p

theorem Reach.edge (m : y ∈ a x) : Reach a x y := fun _ p e => e x p y m

theorem Reach.trans {z : V} (l : Reach a x y) (r : Reach a y z) :
    Reach a x z := fun P p e => r P (l P p e) e

namespace Trace

theorem status (h : Trace I a j s xs t ys) (v : V) :
    (v ∈ ys ∧ color I s v = none ∧ color I t v = some j) ∨
    (v ∉ ys ∧ color I t v = color I s v) := by
  induction h with
  | nil => exact .inr ⟨by simp,rfl⟩
  | skip _ _ ih => exact ih
  | @start s t u x xs ys zs p _ _ ih ik =>
    by_cases e : v = x
    · subst v
      rw [self] at ih
      obtain ⟨_,eq⟩ := ih.resolve_left (by simp)
      exact .inl ⟨by simp,p,(ik.elim (by simp [eq]) (fun h => h.2.trans eq))⟩
    rw [different e] at ih
    rcases ih with ⟨mem,lo,hi⟩|⟨miss,eq⟩
    · exact .inl ⟨by simp [mem],lo,ik.elim (fun h => h.2.2) (fun h => h.2.trans hi)⟩
    rcases ik with ⟨mem,lo,hi⟩|⟨none,e'⟩
    · exact .inl ⟨by simp [mem],eq.symm.trans lo,hi⟩
    exact .inr ⟨by simp [miss,none,e],e'.trans eq⟩

theorem new (h : Trace I a j s xs t ys) (m : x ∈ ys) :
    color I s x = none ∧ color I t x = some j :=
  ((h.status x).resolve_right (fun z => z.1 m)).2

theorem old (h : Trace I a j s xs t ys) (m : x ∉ ys) :
    color I t x = color I s x := ((h.status x).resolve_left (fun z => m z.1)).2

theorem keep (h : Trace I a j s xs t ys) (m : color I s x ≠ none) :
    color I t x ≠ none := by
  rw [h.old (fun p => m (h.new p).1)];exact m

theorem covered (h : Trace I a j s xs t ys) (m : x ∈ xs) :
    color I t x ≠ none := by
  induction h with
  | nil => contradiction
  | skip p r ih =>
    rcases List.mem_cons.mp m with rfl|q
    · exact r.keep p
    exact ih q
  | start _ l r _ ih =>
    rcases List.mem_cons.mp m with rfl|q
    · exact r.keep (l.keep (by rw [self]; simp))
    exact ih q

theorem closed (h : Trace I a j s xs t ys) (m : x ∈ ys) (e : y ∈ a x) :
    color I t y ≠ none := by
  induction h with
  | nil => contradiction
  | skip _ _ ih => exact ih m
  | start _ l r il ir =>
    rcases List.mem_append.mp m with q|q
    · exact ir q
    apply r.keep
    rcases List.mem_cons.mp q with rfl|q
    · exact l.covered e
    exact il q

theorem reaches (h : Trace I a j s xs t ys) (m : x ∈ ys) :
    ∃ y ∈ xs, Reach a y x := by
  induction h with
  | nil => contradiction
  | skip _ _ ih =>
    obtain ⟨y,e,w⟩ := ih m
    exact ⟨_,List.mem_cons_of_mem _ e,w⟩
  | start _ _ _ il ir =>
    rcases List.mem_append.mp m with p|p
    · obtain ⟨y,e,w⟩ := ir p
      exact ⟨_,List.mem_cons_of_mem _ e,w⟩
    refine ⟨_,List.mem_cons_self ..,?_⟩
    rcases List.mem_cons.mp p with rfl|q
    · exact .id _
    obtain ⟨y,e,w⟩ := il q
    exact (Reach.edge e).trans w

theorem unique (h : Trace I a j s xs t ys) : ys.Nodup := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | start _ l r il ir =>
    rw [List.nodup_append,List.nodup_cons]
    refine ⟨ir,⟨fun p => ?_,il⟩,?_⟩
    · have := (l.new p).1
      rw [self] at this; contradiction
    intro x p y q eq
    subst y
    apply absurd (r.new p).1
    rcases List.mem_cons.mp q with rfl|q
    · exact l.keep (by rw [self]; simp)
    rw [(l.new q).2]
    simp

end Trace

end Diameter.Strong
