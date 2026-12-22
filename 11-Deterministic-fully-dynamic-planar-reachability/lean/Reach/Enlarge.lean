module
public import Reach.LastExit

@[expose] public section

/-! Simultaneously adjoin the exterior parts paired across the
region boundary. The enlarged part of each side stays connected. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

def enlarge (p : Ends V E) (K : List E) (R : PredV V)
    (B : V → VertexTree V) (m : PredV E) (v : V) :=
  R v ∨ ∃ f x y, leaves p K R f x y ∧ m f ∧ cell B y v = true

theorem entered (s : Parts p L B k) (l : leaves p K R f x y) (q : m f) :
    enlarge p K R B m y := .inr ⟨_,_,_,l,q,s.inside _⟩

namespace Frame
variable (h : Frame p K e R L B k) (r : Region p K e R)
include h

theorem wider (m : PredV E) : Closed B (enlarge p K R B m) := by
  rintro u v eq (t|⟨f,x,y,l,q,b⟩)
  · exact .inl (h.closed _ _ eq t)
  exact .inr ⟨_,_,_,l,q,h.parts.co.mpr ((h.parts.co.mp b).trans eq)⟩

theorem away (l : leaves p K R f x y) (q : m f) (b : cell B y v = true) (r : Region p K e R) :
    within p K e (enlarge p K R B m) f ∧
    Path (links p (within p K e (enlarge p K R B m))) y v := by
  constructor
  · refine ⟨l.1,r.different l,?_⟩
    have a : enlarge p K R B m x := .inl l.2.2.1
    have c := entered h.parts l q
    rcases l.2.1 with v|v <;> rw [v]
    · exact ⟨a,c⟩
    exact ⟨c,a⟩
  apply (h.parts.conn _ _ _ (h.parts.inside _) b).expand
  rintro _ _ ⟨g,⟨z,u⟩,j⟩
  obtain ⟨d,w⟩ := Bool.and_eq_true_iff.mp u
  have ne : g ≠ e := by
    rintro rfl
    exact (h.external r l.2.2.2 d).1 r.ends.1
  exact .edge ⟨_,⟨h.ver.sub z,ne,.inr ⟨_,_,_,l,q,d⟩,.inr ⟨_,_,_,l,q,w⟩⟩,j⟩

include r
theorem walk (g : enlarge p K R B m v) :
    Path (links p (within p K e (enlarge p K R B m))) (anchor p e (bankOf p K e v)) v := by
  have old (x : V) (t : R x) :
      Path (links p (within p K e (enlarge p K R B m))) (anchor p e (bankOf p K e x)) x := by
    apply (r.route _ t).expand
    rintro _ _ ⟨a,⟨z,w,q,d⟩,j⟩
    exact .edge ⟨_,⟨z,w,.inl q,.inl d⟩,j⟩
  rcases g with t|⟨f,x,y,l,q,b⟩
  · exact old _ t
  have z := (r.same_bank l).trans (h.external r l.2.2.2 b).2
  rw [← z]
  have t := h.away l q b r
  exact (old _ l.2.2.1).trans ((Path.edge ⟨_,t.1,l.2.1⟩).trans t.2)

end Frame
end Reach.Pairs
