module

public import Diameter.Rotation.QExchange

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! Connected colors and extraction of a separating bond. -/
namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {x y z : V}
  {P Q R : V → Prop} {d : D}

def Cut (A : Layout V D) (P : V → Prop) (d : D) := P (A.vertex d) ≠ P (A.End d)

def Inside (A : Layout V D) (P Q : V → Prop) :=
  ∀ d, P (A.vertex d) → P (A.End d) → Q (A.vertex d) = Q (A.End d)

def Connected (A : Layout V D) (P : V → Prop) :=
  ∀ Q, A.Inside P Q → ∀ x y, P x → P y → Q x = Q y

def Neg (P : V → Prop) := fun v => ¬ P v

structure Bond (A : Layout V D) (P : V → Prop) : Prop where
  yes : A.Connected P
  no : A.Connected (Neg P)
  hit : ∃ d, A.Cut P d

def Component (A : Layout V D) (P : V → Prop) (x y : V) :=
  P x ∧ P y ∧ ∀ Q, A.Inside P Q → Q x = Q y

theorem swap (eq : (P x) = (P y)) : Neg P x = Neg P y := by simp only [Neg,eq]

theorem neg_cut (A : Layout V D) (P : V → Prop) (d : D) :
    A.Cut (Neg P) d ↔ A.Cut P d := by
  unfold Cut Neg
  constructor
  · exact fun ne eq => ne (by rw [eq])
  · intro ne eq
    have e : (¬¬ P (A.vertex d)) = (¬¬ P (A.End d)) := by rw [eq]
    exact ne (by simpa using e)

theorem Cut.turn (ok : A.Valid face) (hit : A.Cut P d) : A.Cut P (A.rev d) := by
  rw [Cut,End,ok.dual]
  exact Ne.symm hit

theorem Cut.diff (h : A.Cut P d) : P (A.vertex d) ↔ ¬P (A.End d) := by
  constructor
  · exact fun p q => h (propext (by simp [p,q]))
  · intro q
    exact Classical.byContradiction fun p => h (propext (by simp [p,q]))

theorem transition (ok : A.Valid face) (p : P x) (q : ¬P y) :
    ∃ d, P (A.vertex d) ∧ ¬P (A.End d) := by
  apply Classical.byContradiction
  intro none
  exact q (ok.link P (fun d a => Classical.byContradiction (fun b => none ⟨d,a,b⟩)) x y p)

theorem change (ok : A.Valid face) (p : P x) (q : ¬P y) : ∃ d, A.Cut P d := by
  obtain ⟨d,u,v⟩ := transition ok p q
  exact ⟨d,fun e => v (Eq.mp e u)⟩

namespace Component

theorem self (A : Layout V D) (p : P x) : A.Component P x x := ⟨p,p,fun _ _ => rfl⟩

theorem next (p : A.Component P x (A.vertex d)) (q : P (A.End d)) :
    A.Component P x (A.End d) :=
  ⟨p.1,q,fun _ h => (p.2.2 _ h).trans (h d p.2.1 q)⟩

theorem turn (ok : A.Valid face) (p : A.Component P x (A.End d)) (q : P (A.vertex d)) :
    A.Component P x (A.vertex d) := by
  have e : A.End (A.rev d) = A.vertex d := by rw [End,ok.dual]
  rw [←e] at q ⊢
  exact next (d:=A.rev d) p q

theorem sub (ok : A.Valid face) (c : A.Cut (A.Component P x) d) : A.Cut P d := by
  intro same
  apply c
  exact propext ⟨fun p => next p (Eq.mp same p.2.1),fun p => turn ok p (Eq.mpr same p.2.1)⟩

theorem connected (ok : A.Valid face) (P : V → Prop) (x : V) :
    A.Connected (A.Component P x) := by
  intro Q h y z p q
  let W v := A.Component P x v ∧ Q v
  have ins : A.Inside P W := by
    intro d u v
    apply propext
    constructor
    · rintro ⟨a,b⟩
      have c := a.next v
      exact ⟨c,Eq.mp (h d a c) b⟩
    · rintro ⟨a,b⟩
      have c := a.turn ok u
      exact ⟨c,Eq.mpr (h d c a) b⟩
  have e := (p.2.2 W ins).symm.trans (q.2.2 W ins)
  simpa [W,p,q] using e

/-- Filling all complementary components except one leaves both
    colors connected. -/
theorem complement (ok : A.Valid face) (h : A.Connected P) (p : P x) (y : V) :
    A.Connected (Neg (A.Component (Neg P) y)) := by
  let T := A.Component (Neg P) y
  intro Q eq u v hu hv
  have miss : ∀ w, P w → ¬ T w := fun _ hw e => e.2.1 hw
  have inside : A.Inside P Q := fun d l r => eq d (miss _ l) (miss _ r)
  let bad w := ¬T w ∧ Q w ≠ Q x
  have out : ∀ w, bad w → ¬P w := fun _ e a => e.2 (h _ inside _ _ a p)
  have step : ∀ d, bad (A.vertex d) → bad (A.End d) := by
    rintro d b
    have s : ¬ T (A.End d) := fun h => b.1 (Component.turn ok h (out _ b))
    exact ⟨s,fun e => b.2 ((eq _ b.1 s).trans e)⟩
  have same : ∀ w, ¬T w → Q w = Q x := by
    intro w e
    exact Classical.byContradiction fun ne => out x (ok.link bad step w x ⟨e,ne⟩) p
  exact (same _ hu).trans (same _ hv).symm

end Component

theorem subbond (ok : A.Valid face) (p : P x) (q : ¬P y) :
    ∃ B, A.Bond B ∧ B x ∧ ¬ B y ∧ ∀ d, A.Cut B d → A.Cut P d := by
  let C := A.Component P x
  let T := A.Component (Neg C) y
  have U : C x := Component.self _ p
  have V : T y := Component.self _ (show Neg C y from fun e => q e.2.1)
  have X : ¬ T x := fun e => e.2.1 U
  have a := Component.complement ok (Component.connected ok P x) U y
  have b : A.Connected (Neg (Neg T)) := by
    have e : Neg (Neg T) = T := by funext v; simp [Neg]
    rw [e]
    exact Component.connected ok _ _
  have Y : ¬Neg T y := fun e => e V
  refine ⟨Neg T,⟨a,b,change ok (show Neg T x from X) Y⟩,X,Y,?_⟩
  intro d h
  have t := (neg_cut _ _ _).mp h
  exact Component.sub ok ((neg_cut _ _ _).mp (Component.sub ok t))

end Planar.QCircuit.Layout
