module
public import Reach.Live

@[expose] public section

/-! The controller is a fixed next-state function, not a sequence
of witnesses chosen with foresight. Its cut estimate quantifies
over all partitions independently of the live drawing. -/
namespace Reach.Patch
open Flux Boundary
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
    {U : List V} {D : List F} {R w : Nat}

def limit (d R : Nat) := 1+d/R+2*R

structure Managed (p : Ends V E) (w : Nat) (s : State F E) : Prop where
  subset : sub s.tree s.live
  acyclic : Decrement.Acyclic p s.tree
  covers : spans p s.tree s.live
  width : ∀ a k, Budget (fun e => s.tree e ∧ Boundary.cut p a e) k →
    Budget (fun e => s.live e ∧ Boundary.cut p a e) (k*w+s.additions)

structure Online (p : Ends V E) (L : List E) (w : Nat)
    (initial : State F E) (next : State F E → Operation E → State F E)
    (inv : State F E → Prop) : Prop where
  init : inv initial
  start : initial.live = (fun e => e ∈ L)
  none : initial.additions = 0
  invariant : ∀ s, inv s → Managed p w s
  step : ∀ s o, inv s → inv (next s o) ∧ Change s o (next s o)

variable {I : Decrement.State F E → Prop} {update : Decrement.State F E → E → Decrement.State F E}
    {s : Run F E}

theorem Machine.managed (m : Machine p L w I update) (h : Ready p L I s) : Managed p w s := by
  refine ⟨h.extend.usingGraph,h.extend.acyclic,h.extend.covers,?_⟩
  intro a k few
  have old : Budget (fun e => Decrement.tree L s.core e ∧ Boundary.cut p a e) k :=
    few.sub (Nat.le_refl _) (fun _ u => ⟨h.extend.keep _ u.1,u.2⟩)
  apply (Decrement.exposure (m.fits _ h.core) a _ old h.few).sub (Nat.le_refl _)
  rintro e ⟨v,x⟩
  exact ⟨Classical.or_iff_not_imp_left.mpr (fun q => ⟨v,q⟩),x⟩

theorem Machine.ready (m : Machine p L w I update) (z : Decrement.State F E)
    (q : I z) (off : ∀ e, ¬z.X e) :
    Ready p L I ⟨z,fun e => e ∈ L,Decrement.tree L z,0⟩ := by
  have v := m.fits z q
  exact ⟨q,fun _ i => i.1,
    ⟨fun _ k => k,fun _ k => k.1,v.1,fun e k => v.2.2.1 _ ⟨k,off e⟩⟩,
    ⟨[],Nat.le_refl _,fun e k => False.elim (k.2 ⟨k.1,off e⟩)⟩⟩

theorem Machine.online (m : Machine p L w I update) (z : Decrement.State F E)
    (q : I z) (off : ∀ e, ¬z.X e) :
    ∃ initial : Run F E, ∃ next inv, Online p L w initial next inv := by
  classical
  have can (s : Run F E) (o : Operation E) :
      ∃ u, Ready p L I s → Ready p L I u ∧ Change s o u := by
    by_cases h : Ready p L I s
    · have option : ∃ u, Ready p L I u ∧ Change s o u := by
        cases o
        · exact h.insert _
        · exact m.erase h _
      obtain ⟨u,b⟩ := option
      exact ⟨u,fun _ => b⟩
    · exact ⟨s,fun g => False.elim (h g)⟩
  exact ⟨_,fun s o => Classical.choose (can s o),_,m.ready z q off,rfl,rfl,
    fun _ h => m.managed h,fun s o => Classical.choose_spec (can s o)⟩

variable [DecidableEq V] [DecidableEq F] [DecidableEq E] [Inhabited E]

theorem controller (s : Sphere p d L U D) (sub : Cubic p L) (pos : 0 < R) :
    ∃ initial : Run F E, ∃ next inv,
      Online p L (limit D.length R) initial next inv := by
  obtain ⟨z,update,I,h,o,v,a⟩ := Decrement.snapshot s sub pos
  have m : Machine p L (limit D.length R) I update := ⟨v,a⟩
  exact m.online z h o

end Reach.Patch
