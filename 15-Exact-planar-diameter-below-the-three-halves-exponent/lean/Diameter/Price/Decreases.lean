module

public import Diameter.Toward

@[expose] public section

/-!
# Finite convergence of signed relaxation

A strict improvement forces a chain of strict improvements. A
vertex repeated in that chain would give a negative closed walk.
Only the endpoints of possible transitions need to be counted.
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

def Safe (H : Graph X) := ∀ x c, Walk H x x c → 0 ≤ c

def Feasible (H : Graph X) (p : X → Int) :=
  ∀ x y c, H x y c → p x ≤ c + p y

theorem Feasible.walk {p : X → Int} (h : Feasible H p) (q : Walk H x y c) :
    p x ≤ c + p y := by
  induction q with
  | nil => omega
  | step e _ ih => have := h _ _ _ e;omega

theorem Feasible.safe {p : X → Int} (h : Feasible H p) : Safe H := by
  intro x c w
  have := h.walk w
  omega

structure Sequence (H : Graph X) (d : Nat → X → Int) : Prop where
  start : ∀ x, d 0 x = 0
  step : ∀ t x y c, H x y c → d (t+1) x ≤ c + d t y
  witness : ∀ t x, d (t+1) x = 0 ∨ ∃ y c, H x y c ∧ d (t+1) x = c + d t y
  zero : ∀ t x, d t x ≤ 0

def Covers (H : Graph X) (xs : List X) := ∀ u v a, H u v a → u ∈ xs ∧ v ∈ xs

namespace Sequence

variable {d : Nat → X → Int} {xs : List X} (q : Sequence H d) (s : Safe H) (v : Covers H xs)
include q

theorem drops (x : X) (j : Nat) : d (j+1) x ≤ d j x := by
  induction j generalizing x with
  | zero => rw [q.start];exact q.zero _ _
  | succ j ih =>
    rcases q.witness j x with e|⟨y,c,h,u⟩
    · rw [e]; exact q.zero _ _
    have := q.step (j+1) x y _ h
    have := ih y
    omega

theorem decreases (x : X) {i j : Nat} (h : i ≤ j) : d j x ≤ d i x := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans (q.drops ..) ih

theorem cause {t : Nat} (hit : d (t+1) x < d t x) :
    ∃ y c, H x y c ∧ d (t+1) x = c + d t y := by
  apply (q.witness t x).resolve_left
  have := q.zero t x
  omega

include s v

theorem trail (t : Nat) (hit : d (t+1) x < d t x) :
    ∃ ys : List X, ys.Nodup ∧ ys.length = t+2 ∧ ys ⊆ xs ∧
      ∀ z ∈ ys, ∃ i b, i ≤ t+1 ∧ Walk H x z b ∧ d (t+1) x = b + d i z := by
  induction t generalizing x with
  | zero =>
    obtain ⟨y,c,h,e⟩ := q.cause hit
    obtain ⟨a,b⟩ := v _ _ _ h
    have ne : x ≠ y := by
      intro eq
      subst y
      have := s _ _ (.one h)
      omega
    refine ⟨[x,y],by simp [ne],rfl,by simp [a,b],?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|r
    · exact ⟨0+1,0,Nat.le_refl _,.nil _,(Int.zero_add _).symm⟩
    obtain rfl := List.mem_singleton.mp r
    exact ⟨0,_,by omega,.one h,e⟩
  | succ t ih =>
    obtain ⟨y,c,h,e⟩ := q.cause hit
    have less : d (t+1) y < d t y := by
      have := q.step t x y _ h
      omega
    obtain ⟨ys,u,len,sub,r⟩ := ih less
    have fresh : x ∉ ys := by
      intro m
      obtain ⟨i,b,l,p,a⟩ := r x m
      have := s _ _ (.step h p)
      have := q.decreases x l
      omega
    refine ⟨x::ys,List.nodup_cons.mpr ⟨fresh,u⟩,by simp [len],
      List.cons_subset.mpr ⟨(v _ _ _ h).1,sub⟩,?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,0,Nat.le_refl _,.nil _,(Int.zero_add _).symm⟩
    obtain ⟨i,b,l,p,a⟩ := r z m
    exact ⟨i,_,by omega,.step h p,by omega⟩

theorem solves {t} (long : xs.length ≤ t+1) : Feasible H (d t) := by
  intro x y c h
  apply Int.le_trans _ (q.step t _ _ _ h)
  apply Int.le_of_not_gt
  intro less
  obtain ⟨ys,u,l,m,_⟩ := q.trail s v t less
  have := u.length_le_of_subset m
  omega

end Sequence

end Diameter.Price
