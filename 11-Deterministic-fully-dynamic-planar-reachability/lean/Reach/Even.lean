module
public import Reach.Exterior

@[expose] public section

/-! Closing a comparison region under one matching takes a single
enlargement. A previously selected edge touching the exterior must
then have both endpoints there. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

theorem touches (s : Parts p L B k) (z : Closed B R) (h : even p R m)
    (q : m f) (g : meets (qends p B) f (rep B x)) :
    (R x ↔ R (p f).1) ∧ (R x ↔ R (p f).2) := by
  have on (y) (a : rep B x = rep B y) : R x ↔ R y :=
    ⟨z _ _ (s.eq.mp a),z _ _ (s.eq.mp a).symm⟩
  rcases g with t|t
  · exact ⟨on _ t,(on _ t).trans (h _ q)⟩
  exact ⟨(on _ t).trans (h _ q).symm,on _ t⟩

theorem exterior (s : Parts p L B k) (z : Closed B R) (h : even p R m)
    (q : m f) (g : meets (qends p B) f (rep B x)) (r : ¬ R x) : outside p R f := by
  have t := touches s z h q g
  exact ⟨fun a => r (t.1.mpr a),fun a => r (t.2.mpr a)⟩

theorem Frame.capture (h : Frame p K e R L B k) (a : selection p L B m)
    (q : m f) (j : joins p f x y) (b : enlarge p K R B m x) : enlarge p K R B m y := by
  by_cases i : R y
  · exact .inl i
  rcases b with r|⟨g,u,v,l,t,d⟩
  · exact entered h.parts ⟨h.ver.sub (in_live.mp (a.good _ q).1).1,j,r,i⟩ q
  have reach : meets (qends p B) g (rep B x) := by
    rw [← h.parts.mark.mp d]
    exact (onedge (joins_map l.2.1 _)).2
  have eq := a.apart _ _ _ t q reach (onedge (joins_map j _)).1
  subst g
  have no : ¬R x := fun z => l.2.2.2 (h.closed _ _ (h.parts.same _ _ d) z)
  unfold joins at j
  have e' := l.2.1
  unfold joins at e'
  have uv : R u := l.2.2.1
  grind

theorem Frame.lock (h : Frame p K e R L B k) (a : selection p L B m) :
    even p (enlarge p K R B m) m :=
  fun _ q => ⟨h.capture a q (.inl rfl),h.capture a q (.inr rfl)⟩

theorem close_parent (s : Parts p L B k) (z : Closed B R) (a : selection p L B m)
    (h : even p R m) : Closed (contract p B m) R := by
  intro x y eq t
  have g := (made s a).co.mpr eq
  unfold cell at g
  rcases choices a x with ⟨_,u⟩|⟨f,q,w,u⟩ <;> rw [u] at g
  · exact z _ _ (s.co.mp g) t
  exact (touches s z h q ((all_hits s).mp g)).1.mpr ((touches s z h q w).1.mp t)

theorem keep_even (w : Frame p K e R L B k) (h : even p R m)
    (a : selection p L B n) (kept : ∀ f, outside p R f → m f → n f) :
    even p (enlarge p K R B n) m := by
  have both {x y : V} (f) (q : m f) (j : joins p f x y) (t : enlarge p K R B n x) :
      enlarge p K R B n y := by
    have b : R x ↔ R y := by
      have d := h _ q
      rcases j with u|u <;> rw [u] at d
      · exact d
      exact d.symm
    by_cases g : R x
    · exact .inl (b.mp g)
    have o : outside p R f := exterior w.parts w.closed h q (onedge (joins_map j _)).1 g
    exact w.capture a (kept _ o q) j t
  intro f q
  exact ⟨both (x:=(p f).1) (y:=(p f).2) _ q (.inl rfl),
    both (x:=(p f).2) (y:=(p f).1) _ q (.inr rfl)⟩

end Reach.Pairs
