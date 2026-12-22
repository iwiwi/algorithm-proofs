module
public import Reach.Roots

@[expose] public section

/-! The comparison region is connected on each side of the edited
edge. Coordinates are always taken in the larger forest. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

def anchor (p : Ends V E) (e : E) (b : Bool) := if b then (p e).1 else (p e).2
noncomputable abbrev bankOf (p : Ends V E) (K : List E) (e : E) := axis p (member K) e

def within (p : Ends V E) (K : List E) (e : E) (R : PredV V) :=
  fun f => f ∈ K ∧ f ≠ e ∧ R (p f).1 ∧ R (p f).2

def leaves (p : Ends V E) (K : List E) (R : PredV V) (f : E) (x y : V) :=
  f ∈ K ∧ joins p f x y ∧ R x ∧ ¬R y

def outer (p : Ends V E) (K : List E) (R : PredV V) (f : E) :=
  ∃ x y, leaves p K R f x y

def facing (p : Ends V E) (K : List E) (e : E) (R : PredV V) (b : Bool) (f : E) :=
  ∃ x y, leaves p K R f x y ∧ bankOf p K e x = b

structure Region (p : Ends V E) (K : List E) (e : E) (R : PredV V) : Prop where
  edge : e ∈ K
  mark : ∀ b, R (anchor p e b)
  route : ∀ x, R x → Path (links p (within p K e R)) (anchor p e (bankOf p K e x)) x
  few : ∀ b, Budget (facing p K e R b) 2

omit [DecidableEq V] in
theorem bank_anchor (ac : Acyclic p (member K)) (m : e ∈ K) (b : Bool) :
    bankOf p K e (anchor p e b) = b := by
  unfold bankOf axis
  rw [ite_eq_left (show member K e from m)]
  cases b
  · exact Decrement.last ac m
  exact Decrement.first _ _ _

omit [DecidableEq V] in
theorem restore_anchor (ac : Acyclic p (member K)) (m : e ∈ K) (g : meets p e x) :
    anchor p e (bankOf p K e x) = x := by
  rcases g with rfl|rfl
  · change anchor p e (bankOf p K e (anchor p e true)) = _
    rw [bank_anchor ac m]; rfl
  change anchor p e (bankOf p K e (anchor p e false)) = _
  rw [bank_anchor ac m]; rfl

theorem at_ends (h : Pool p K U) (l : e ∈ K) : Region p K e (meets p e) := by
  constructor
  · exact l
  · intro b; cases b
    · exact Or.inr rfl
    exact Or.inl rfl
  · intro x g; rw [restore_anchor h.tree l g]; exact .nil
  intro b
  have r : e ∈ star p (anchor p e b) K := by
    apply (star_mem _ _ _ _).mpr
    exact ⟨l,by cases b; exact .inr rfl; exact .inl rfl⟩
  apply (less_one r).sub (by have := h.sub (anchor p e b); omega)
  rintro f ⟨x,y,⟨m,j,t,v⟩,s⟩
  have eq := restore_anchor h.tree l t
  rw [s] at eq
  rw [star_mem,eq]
  exact ⟨⟨m,by rcases j with u|u <;> simp [meets,u]⟩,fun q =>
    v (by subst f; rcases j with u|u <;> simp [meets,u])⟩

namespace Region
variable (r : Region p K e R)
include r

omit [DecidableEq V] in
theorem ends : R (p e).1 ∧ R (p e).2 := ⟨r.mark true,r.mark false⟩

omit [DecidableEq V] in
theorem different (l : leaves p K R f x y) : f ≠ e := by
  rintro rfl
  have h := r.ends
  rcases l.2.1 with v|v <;> rw [v] at h
  · exact l.2.2.2 h.2
  exact l.2.2.2 h.1

omit [DecidableEq V] in
theorem same_bank (l : leaves p K R f x y) : bankOf p K e x = bankOf p K e y :=
  stays (t:=member K) l.1 l.2.1 (r.different l)

omit [DecidableEq V] in
theorem four : Budget (outer p K R) 4 := by
  apply ((r.few false).union (r.few true)).sub (Nat.le_refl _)
  rintro f ⟨x,y,g⟩
  cases b : bankOf p K e x
  · exact .inl ⟨x,y,g,b⟩
  exact .inr ⟨x,y,g,b⟩

end Region
end Reach.Pairs
