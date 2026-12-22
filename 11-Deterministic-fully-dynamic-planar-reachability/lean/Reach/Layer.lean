module
public import Reach.ComponentWidth

@[expose] public section

/-! A deletion system is expressed by a relation on surviving
edges and selected edges. Existential internal witnesses can be
chosen again on the current state only. This presentation allows
composition across arbitrarily many snapshot components. -/
namespace Reach.Patch
open Flux Decrement
variable {V E F : Type} {p : Ends V E} {d : Ends F E}
    {S A B T N : PredV E} {w : Nat}

structure Layer (p : Ends V E) (w : Nat) (A T : PredV E) : Prop where
  selected : sub T A
  acyclic : Acyclic p T
  full : spans p T A
  width : ∀ a k, Budget (fun e => T e ∧ Boundary.cut p a e) k →
    Budget (fun e => A e ∧ Boundary.cut p a e) (k*w)

structure Loss (T N : PredV E) (e : E) : Prop where
  stays : sub (Free.remove T e) N
  gains : Budget (fun f => N f ∧ ¬T f) 1

def Law (p : Ends V E) (w : Nat) (S : PredV E) :=
  ∃ ok : PredV E → PredV E → Prop,
    (∃ T, ok S T) ∧
    (∀ A T, ok A T → sub A S ∧ Layer p w A T) ∧
    ∀ A T e, ok A T → A e → ∃ N, ok (Free.remove A e) N ∧ Loss T N e

theorem Layer.larger (h : Layer p w A T) {b : Nat} (le : w ≤ b) : Layer p b A T :=
  ⟨h.selected,h.acyclic,h.full,fun a k few =>
    (h.width a k few).sub (Nat.mul_le_mul_left _ le) (fun _ q => q)⟩

theorem Law.larger (h : Law p w S) {b : Nat} (le : w ≤ b) : Law p b S := by
  obtain ⟨ok,z,v,q⟩ := h
  exact ⟨ok,z,fun A T r => ⟨(v _ _ r).1,(v _ _ r).2.larger le⟩,q⟩

theorem empty (p : Ends V E) (w : Nat) : Law p w (fun _ => False) := by
  let off : PredV E := fun _ => False
  refine ⟨fun A T => A = off ∧ T = off,⟨_,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨fun _ k => k,fun _ k => k,fun _ k => False.elim k,fun _ k => False.elim k,
      fun _ _ _ => ⟨[],Nat.zero_le _,fun _ k => False.elim k.1⟩⟩
  · rintro _ _ _ ⟨rfl,rfl⟩ k
    exact False.elim k

theorem law_of_snapshot {L : List E} {U : List V} {D : List F} {R : Nat}
    [DecidableEq V] [DecidableEq F] [DecidableEq E] [Inhabited E]
    (s : Sphere p d L U D) (c : Cubic p L) (pos : 0 < R) :
    Law p (limit D.length R) (fun e => e ∈ L) := by
  obtain ⟨z,step,I,init,off,valid,advance⟩ := snapshot s c pos
  let ok := fun A T => ∃ q, I q ∧ A = surviving L q ∧ T = Decrement.tree L q
  refine ⟨ok,⟨_,z,init,?_,rfl⟩,?_,?_⟩
  · funext e
    exact propext ⟨fun k => ⟨k,off e⟩,fun k => k.1⟩
  · rintro _ _ ⟨q,h,rfl,rfl⟩
    have fit := valid q h
    refine ⟨fun _ r => r.1,fit.2.1,fit.1,fit.2.2.1,?_⟩
    intro a k few
    have b := exposure fit a (fun _ => False) few
      (show Budget (fun _ : E => False) 0 from ⟨[],Nat.le_refl 0,fun _ r => r.elim⟩)
    exact b.sub (Nat.le_refl _) (fun _ n => ⟨.inl n.1,n.2⟩)
  · rintro _ _ e ⟨q,h,rfl,rfl⟩ k
    obtain ⟨v,u⟩ := advance q e h k.1
    refine ⟨_,⟨_,v,?_,rfl⟩,?_,u.gains⟩
    · funext f
      apply propext
      simp [Free.remove,surviving,u.deleted,Free.insert,and_assoc]
    · exact fun f r => Classical.byContradiction (fun n => r.2 (u.lost f r.1 n))

end Reach.Patch
