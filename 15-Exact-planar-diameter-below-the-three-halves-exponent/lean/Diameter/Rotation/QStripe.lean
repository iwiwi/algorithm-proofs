module

public import Diameter.Rotation.QSupport

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {a : A.Tree} {x y : F} {d e : D}

def Horizontal (a : A.Tree) (i : Nat) (d : D) :=
  a.depth (A.vertex d) = i ∧ a.depth (A.End d) = i

structure Rim (a : A.Tree) (face : D → F) (i : Nat) (zone : F → Prop) : Prop where
  outer : (A.mirror face).Connected (Neg zone)
  level : ∀ d, A.Cross face zone d → Horizontal a i d

structure Stripe (a : A.Tree) (face : D → F) where
  lo : Nat
  hi : Nat
  lt : lo < hi
  bottom : F → Prop
  top : F → Prop
  left : Rim a face lo bottom
  right : Rim a face hi top

def Stripe.core (s : Stripe a face) := fun x => ¬ s.bottom x ∧ ¬ s.top x

variable {s : Stripe a face} {Q : F → Prop}

theorem Rim.empty (ok : A.Valid face) (a : A.Tree) (i) : Rim a face i (fun _ => False) := by
  refine ⟨?_,fun d h => False.elim (h rfl)⟩
  intro Q g x y _ _
  exact propext (uniform (full ok.mirror) (fun d _ => Iff.of_eq
    (g d (fun h => h) (fun h => h))) x y)

theorem Stripe.only_rim (s : Stripe a face) (G : A.Sphere face n h f)
    (w : (A.mirror face).Bond Q)
    (z : ∀ d, A.Cross face Q d → A.Cross face s.bottom d ∨ A.Cross face s.top d) :
    ∀ x y, s.core x → s.core y → Q x = Q y := by
  have eq : ∀ d, A.Cross face Q d → a.depth (A.vertex d) = a.depth (A.End d) := by
    intro d hit
    rcases z d hit with c|c
    · have := s.left.level _ c; exact this.1.trans this.2.symm
    · have := s.right.level _ c; exact this.1.trans this.2.symm
  obtain ⟨d,hit⟩ := w.hit
  have k := s.lt
  intro x y hx hy
  rcases z d hit with l|r
  · apply s.left.outer _ _ _ _ hx.1 hy.1
    intro e out other
    apply Classical.byContradiction
    intro p
    rcases z e p with h|h
    · exact h (propext (by exact ⟨fun v => False.elim (out v),fun v => False.elim (other v)⟩))
    · have := (s.left.level _ l).1
      have := (s.right.level _ h).1
      have := w.support G a.depth eq hit p
      omega
  · apply s.right.outer _ _ _ _ hx.2 hy.2
    intro e out other
    apply Classical.byContradiction
    intro p
    rcases z e p with h|h
    · have := (s.right.level _ r).1
      have := (s.left.level _ h).1
      have := w.support G a.depth eq hit p
      omega
    · exact h (propext (by exact ⟨fun v => False.elim (out v),fun v => False.elim (other v)⟩))

def Stripe.Internal (s : Stripe a face) (d : D) :=
  s.core (face d) ∧ s.core (face (A.rev d))

theorem Stripe.exterior (s : Stripe a face) (Q : F → Prop)
    (ch : A.Cross face (fun v => s.core v ∧ Q v) d) (ne : ¬ s.Internal d) :
    A.Cross face s.bottom d ∨ A.Cross face s.top d := by
  apply Classical.byContradiction
  intro no
  have low : s.bottom (face d) = s.bottom (face (A.rev d)) :=
    Classical.byContradiction fun h => no (.inl h)
  have high : s.top (face d) = s.top (face (A.rev d)) :=
    Classical.byContradiction fun h => no (.inr h)
  have eq : s.core (face d) = s.core (face (A.rev d)) := by unfold core; rw [low,high]
  have a : ¬s.core (face (A.rev d)) := fun h => ne ⟨Eq.mpr eq h,h⟩
  exact ch (propext (by simp [eq,a]))

theorem Stripe.core_transition (s : Stripe a face) (G : A.Sphere face n h f)
    (hx : s.core x) (hy : s.core y) (p : Q x) (q : ¬Q y) :
    ∃ d, s.Internal d ∧ A.Cross face Q d := by
  obtain ⟨B,w,u,v,k⟩ := subbond (P:=fun v => s.core v ∧ Q v) G.toValid.mirror
    (x:=x) (y:=y) ⟨hx,p⟩ (fun e => q e.2)
  apply Classical.byContradiction
  intro no
  have quiet : ∀ d, A.Cross face B d → A.Cross face s.bottom d ∨ A.Cross face s.top d := by
    intro d e
    have t := k d e
    apply s.exterior Q t
    rintro ⟨a,b⟩
    apply no
    exact ⟨d,⟨a,b⟩,fun eq => t (propext (by
      change (s.core (face d) ∧ Q (face d)) ↔ (s.core (face (A.rev d)) ∧ Q (face (A.rev d)))
      simp [a,b,eq]))⟩
  exact v (Eq.mp (s.only_rim G w quiet x y hx hy) u)

theorem Stripe.connected (s : Stripe a face) (G : A.Sphere face n h f) :
    (A.mirror face).Connected s.core := by
  intro Q eq x y hx hy
  have step : ∀ x y, s.core x → s.core y → Q x → Q y := by
    intro u v hu hv p
    apply Classical.byContradiction
    intro q
    obtain ⟨d,h,e⟩ := s.core_transition G hu hv p q
    exact e (eq _ h.1 h.2)
  exact propext ⟨step _ _ hx hy,step _ _ hy hx⟩

end Planar.QCircuit.Layout
