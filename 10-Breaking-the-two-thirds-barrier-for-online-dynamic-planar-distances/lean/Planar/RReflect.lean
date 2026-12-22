module
public import Planar.RTrace

@[expose] public section

namespace Planar.RTrace
open Planar.QCircuit Planar.QCircuit.Layout Planar.QPiece
variable {p q : Piece} {w : p.D → Nat} {δ : p.V → p.V → Nat}
    {u : q.D → Nat} {σ : q.V → q.V → Nat} {k : Nat} {x : p.V} {s t a b : q.V}

abbrev Scene (p : Piece) (w : p.D → Nat) (δ : p.V → p.V → Nat) :=
  p.A.Model p.face p.n p.h p.f w δ

structure Embed (p q : Piece) (w : p.D → Nat) (δ : p.V → p.V → Nat)
    (u : q.D → Nat) (σ : q.V → q.V → Nat) where
  J : Chart p q
  outer : Scene p w δ
  inner : Scene q u σ
  toll : ∀ e, w (J.d e) ≤ u e

namespace Embed
variable (R : Embed p q w δ u σ)

theorem le (s t : q.V) : δ (R.J.v s) (R.J.v t) ≤ σ s t := by
  have trace (s t : q.V) (k) (g : Walk q.graph u s t k) : δ (R.J.v s) (R.J.v t) ≤ k := by
    induction g with
    | nil => simp [R.outer.E.zero]
    | cons e _ ih =>
      rw [R.J.head] at ih
      rw [R.J.tail]
      exact Nat.le_trans (R.outer.E.forward _ _) (Nat.add_le_add (R.toll _) ih)
  exact trace s t _ (R.inner.E _ _).1

def tight (s t : q.V) := δ (R.J.v s) (R.J.v t) = σ s t

theorem up (g : R.tight s t) (d : Via σ t s a) : Via δ (R.J.v t) (R.J.v s) (R.J.v a) := by
  have i := R.le s a
  have j := R.le a t
  have z := R.outer.E.triangle (R.J.v s) (R.J.v a) (R.J.v t)
  unfold Via tight at *
  omega

theorem pull_path (g : Walk q.graph u s t k) (eq : δ (R.J.v s) (R.J.v t) = k)
    (h : Via δ (R.J.v t) (R.J.v s) x) :
    ∃ a, R.J.v a = x ∧ Via σ t s a := by
  induction g with
  | nil r =>
    refine ⟨r,?_,by simp [Via,R.inner.E.zero]⟩
    apply Classical.byContradiction; intro ne
    have := R.outer.E.positive R.outer.c ne
    unfold Via at h; omega
  | @cons y c e path ih =>
    by_cases z : R.J.v (q.graph.tail e) = x
    · exact ⟨_,z,by simp [Via,R.inner.E.zero]⟩
    have down : σ (q.graph.head e) y ≤ c := (R.inner.E _ _).2 _ path
    have right := R.le (q.graph.head e) y
    have left := R.toll e
    have f := R.outer.E.forward (R.J.d e) (R.J.v y)
    rw [←show R.J.v (q.graph.tail e) = p.A.vertex (R.J.d e) from R.J.tail e,
        ←show R.J.v (q.graph.head e) = p.A.End (R.J.d e) from R.J.head e] at f
    have tail : δ (R.J.v (q.graph.head e)) (R.J.v y) = c := by omega
    have step : p.A.StepTo w δ (R.J.v y) (R.J.d e) := by
      unfold StepTo
      rw [←show R.J.v (q.graph.tail e) = p.A.vertex (R.J.d e) from R.J.tail e,
        ←show R.J.v (q.graph.head e) = p.A.End (R.J.d e) from R.J.head e]
      omega
    have v := after_step R.outer h (R.J.tail e) step (Ne.symm z)
    rw [←show R.J.v (q.graph.head e) = p.A.End (R.J.d e) from R.J.head e] at v
    obtain ⟨a,m,r⟩ := ih tail v
    refine ⟨a,m,?_⟩
    have c₁ := R.le (q.graph.tail e) y
    have c₂ := R.inner.E.triangle (q.graph.tail e) a y
    have c₃ : σ (q.graph.tail e) a ≤ u e + σ (q.graph.head e) a := R.inner.E.forward _ _
    unfold Via at *;omega

theorem pull (e : R.tight s t) (h : Via δ (R.J.v t) (R.J.v s) x) :
    ∃ a, R.J.v a = x ∧ Via σ t s a :=
  R.pull_path (R.inner.E s t).1 e h

theorem meet (e : R.tight a t) (f : R.tight b t) {z : q.V} (h : Meeting σ a b t z)
    (k : Common δ (R.J.v a) (R.J.v b) (R.J.v t) x) :
    Via δ (R.J.v t) (R.J.v z) x := by
  obtain ⟨j,rfl,m⟩ := R.pull e k.1
  obtain ⟨i,d,w⟩ := R.pull f k.2
  have : i = j := R.J.unique _ _ d
  subst i
  have l := h.first j ⟨m,w⟩
  have u := R.up e h.common.1
  have z₁ := R.le z j
  have z₂ := R.le j t
  have z₃ := R.le a z
  have p := h.common.1
  have z₄ := R.outer.E.triangle (R.J.v z) (R.J.v j) (R.J.v t)
  unfold tight Via at *
  omega

end Embed
end Planar.RTrace
