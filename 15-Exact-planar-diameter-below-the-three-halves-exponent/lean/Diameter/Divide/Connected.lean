module

public import Diameter.Divide.Layout

@[expose] public section

/-!
# Stars and connectivity on the subdivided map
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Planar.Target

variable {V D F : Type} {m : D → Nat} {A : Layout V D} {face : D → F}
  {d : D} {i j : Nat} {n h f k z : Nat}

theorem stars (q : A.Valid face) (m : D → Nat) :
    Orbits (edgeMap A m).rot (edgeMap A m).vertex := by
  constructor
  · rintro (v|z)
    · obtain ⟨d,rfl⟩ := q.stars.full v
      exact ⟨.inl d,rfl⟩
    exact ⟨.inr (z,true),rfl⟩
  intro a b
  constructor
  · rcases a with x|⟨x,c⟩ <;> rcases b with y|⟨y,d⟩
    · intro e
      have p := (q.stars.iff x y).mp (Sum.inl.inj e)
      exact Along.lift (g:=(edgeMap A m).rot) Sum.inl (fun _ => .more .refl) p
    · exact fun e => nomatch e
    · exact fun e => nomatch e
    intro e
    have := Sum.inr.inj e
    change x = y at this
    subst y
    cases c <;> cases d
    · exact .refl
    · exact .more .refl
    · exact .more .refl
    exact .refl
  exact Along.invariant fun x => by
    cases x with
    | inl d => exact congrArg Sum.inl (q.stars.fixed d)
    | inr p => rfl

variable {p : Node V m → Prop}
    (step : ∀ x, p ((edgeMap A m).vertex x) → p ((edgeMap A m).End x))

include step in
theorem chain (b : i ≤ m d) :
    p (point A d i b) ↔ p (.inl (A.vertex d)) := by
  induction i with
  | zero => exact Iff.rfl
  | succ j ih =>
    have c := Nat.le_of_lt b
    refine Iff.trans ⟨step (outward d j b),?_⟩ (ih c)
    have e := step (inward d j c)
    rw [Layout.End,within b] at e
    exact e

include step in
theorem project (x : Node V m) : p x ↔ p (.inl (home A x)) := by
  rcases x with x|⟨⟨d,i⟩,b⟩
  · exact Iff.rfl
  exact chain step (d:=d) (i:=i+1) b

theorem linked (q : A.Valid face) (m : D → Nat) : (edgeMap A m).Linked := by
  intro p step x y g
  have a (d : D) : p (.inl (A.vertex d)) → p (.inl (A.vertex (A.rev d))) := by
    intro e
    have t := step (atCenter m d) ((chain (A:=A) step (Nat.le_refl (m d))).mpr e)
    rw [middle] at t
    exact (chain step (Nat.le_refl (m (A.rev d)))).mp t
  exact (project step y).mpr (q.link (fun v => p (.inl v)) a _ _ ((project step x).mp g))

end Diameter.Divide
