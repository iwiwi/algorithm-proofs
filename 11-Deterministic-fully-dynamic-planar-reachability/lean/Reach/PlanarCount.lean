module
public import Reach.PlanarIncidence

@[expose] public section

/-! Count each dual edge at most twice, ignoring loops. A lower bound on every nonzero row then bounds the number of dual vertices. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}

variable [DecidableEq V]

def hit (p : Ends V E) (x : V) (e : E) := column p e x
def row (p : Ends V E) (A : List E) (x : V) := A.filter (hit p x)
def weight (p : Ends V E) (A : List E) (U : List V) :=
  (U.map fun x => (row p A x).length).sum

theorem inc (p : Ends V E) (e : E) (A : List E) (U : List V) :
    weight p (e::A) U = (U.filter (column p e)).length + weight p A U := by
  induction U with
  | nil => simp [weight]
  | cons x U ih =>
    unfold weight row hit at *
    cases h : column p e x <;> simp [h] at * <;> omega

theorem bound (p : Ends V E) (A : List E) (t : U.Nodup) : weight p A U ≤ 2*A.length := by
  induction A with
  | nil => clear t; induction U <;> simp_all [weight,row]
  | cons e A ih =>
    have a : (U.filter (column p e)).length ≤ [(p e).1,(p e).2].length := by
      apply Same.smaller (t.filter _)
      intro x l
      have h := touched (List.mem_filter.mp l).2
      simpa [meets] using h
    simp only [List.length_cons,List.length_nil] at a
    rw [inc,List.length_cons]; omega

theorem below (h : ∀ x ∈ U, r ≤ (row p A x).length) :
    r * U.length ≤ weight p A U := by
  induction U with
  | nil => simp
  | cons x U ih =>
    obtain ⟨k,l⟩ := List.forall_mem_cons.mp h
    have s := ih l
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

theorem count (h : ∀ x, used p A x → r ≤ (row p A x).length)
    (f : Forest p C) (s : C ≠ []) (u : C ⊆ A) :
    r * (C.length+1) ≤ 2*A.length := by
  obtain ⟨M,w,rfl⟩ := f
  obtain ⟨D,t,k,d⟩ := forest_locations w s
  rw [←k]
  refine Nat.le_trans (below ?_) (bound p A t)
  intro x m
  obtain ⟨e,v,z⟩ := d _ m
  exact h _ ⟨_,u v,z⟩

end Reach.Planarity
