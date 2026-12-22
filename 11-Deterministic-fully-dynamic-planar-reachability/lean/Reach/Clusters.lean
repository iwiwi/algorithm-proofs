module
public import Reach.Subleaf

@[expose] public section

/-! A topology hierarchy is a binary partition of a spanning
subgraph with single vertices as leaves. Only nonsingletons have
the two-exit restriction. -/
namespace Reach.Thirds
open Flux Tape Boundary
variable {V E : Type} {p : Ends V E} {t : PredV E}
    {a : Signal V} {c : Bool → Signal V} {L : List E} {W N H : Nat}

inductive Clusters [DecidableEq V] (p : Ends V E) (t : PredV E) :
    Signal V → Nat → Nat → Prop where
  | leaf (v : V) : Clusters p t (unit v) 1 0
  | fork {a : Signal V} {c : Bool → Signal V} {n h : Bool → Nat} : Division p a c → sparse p t a →
      (∀ i, Clusters p t (c i) (n i) (h i)) →
      Clusters p t a (n false + n true) (max (h false) (h true)+1)

def Width (p : Ends V E) (t : PredV E) (W : Nat) :=
  ∀ a, sparse p t a → Budget (cut p a) W

theorem subdivide (h : Division p a c) :
    Division (ends p) (area p a) (fun i => area p (c i)) := by
  refine ⟨fun _ => h.either _,fun i k x => h.disjoint i k (owner p x),?_⟩
  obtain ⟨e,x,y,t,u,v⟩ := h.across
  rcases t with eq|eq
  · refine ⟨.inr e,.inr (e,false),.inr (e,true),.inl rfl,?_,?_⟩ <;>
      simp [area,owner,site,eq,u,v]
  · refine ⟨.inr e,.inr (e,true),.inr (e,false),.inr rfl,?_,?_⟩ <;>
      simp [area,owner,site,eq,u,v]

theorem partition (h : Division p a c) (l : List V) :
    (l.filter a).length = (l.filter (c false)).length + (l.filter (c true)).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have u : a x = true ↔ c false x = true ∨ c true x = true := by
      rw [h.either]
      exact ⟨fun ⟨i,m⟩ => by cases i; exact .inl m; exact .inr m,
        fun q => q.elim (fun t => ⟨false,t⟩) (fun t => ⟨true,t⟩)⟩
    have v : c false x = true → c true x ≠ true :=
      fun m n => Bool.false_ne_true (h.disjoint _ _ _ m n)
    cases s : a x <;> cases b : c false x <;> cases d : c true x <;>
      simp [s,b,d,ih] at u v ⊢ <;> omega

variable [DecidableEq V]
theorem single_size {l : List V} (h : l.Nodup) (v : V) :
    (l.filter (unit v)).length = if v ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨m,t⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    by_cases e : x = v
    · subst x; rw [ite_eq_left (by simp [unit]),List.length_cons,ih t]; simp [m]
    · rw [ite_eq_right (by simp [unit,e]),ih t]; simp [Ne.symm e]

theorem Clusters.leaves (h : Clusters p t a N H) {l : List V} (s : Universe l) :
    (l.filter a).length = N := by
  induction h with
  | leaf v => rw [single_size s.unique,ite_eq_left (s.all _)]
  | fork z _ _ ih => rw [partition z,ih,ih]

variable [DecidableEq E]

theorem Clusters.materialize (h : Clusters p t a N H) (ne : simpleEnds p)
    (sub : Cubic p L) (all : ∀ e, e ∈ L) (w : 3 ≤ W) (cap : Width p t W) :
    Shape (ends p) (rails L) (tree t) W (area p a) N H := by
  induction h with
  | leaf v => exact one_leaf t ne sub all v w
  | fork z x _ ih =>
    exact .fork (subdivide z) (slots_distinct _ _) (boundary (cap _ x)) (sparse_lift x) ih

end Reach.Thirds
