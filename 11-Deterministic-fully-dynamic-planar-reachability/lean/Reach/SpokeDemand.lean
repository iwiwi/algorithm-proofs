module
public import Reach.RestoreLinks

@[expose] public section

/-! Account for every old adjacency when the hub is separated.
Each spoke is assigned to one endpoint. The other endpoint may
use a diagonal exactly at the designated opposite neighbor. -/
namespace Reach.Wagner
open Flux Tape
variable {V : Type} {G : Rel V} {a b u v x y : V}

namespace Hub
variable (h : Hub G a b) (d : Drawing (contract G a b))
variable {s : Rig d.X} {p : d.X → V}
include h

theorem fresh (z : d.X) : d.p z ≠ b := (h.live (d.present z)).2

theorem split_live (p : d.X → V) (stay : ∀ z, d.p z ≠ a → p z = d.p z)
    (take : ∀ z, d.p z = a → two a b (p z)) (z : d.X) : endAt G (p z) := by
  by_cases t : d.p z = a
  · rcases take _ t with e|e
    · rw [e]; exact ⟨_,h.choose.1⟩
    rw [e]; exact h.sym.at_right h.choose.1
  rw [stay z t]
  exact (h.live (d.present z)).1

theorem needed (t : s.t = d.s.t) (stay : ∀ z, d.p z ≠ a → p z = d.p z)
    (l : ∀ z, d.p z = a → wants d a z → p z = a ∨ d.p (d.s.t z) = v)
    (r : ∀ z, d.p z = a → wants d b z → p z = b ∨ d.p (d.s.t z) = u)
    (x y : V) (e : G x y) : restored s p a b u v x y := by
  have main (x y) (e : G x y) (n : ¬ two a b y) : restored s p a b u v x y := by
    have ya : y ≠ a := fun i => n (.inl i)
    have yb : y ≠ b := fun i => n (.inr i)
    have use (z) (m : d.p (d.s.t z) = y) (w : p z = x) : ink s p x y :=
      ⟨z,t.symm ▸ d.active z,w,by rw [t,stay _ (fun f => ya (m.symm.trans f)),m]⟩
    by_cases xa : x = a
    · subst x
      obtain ⟨z,_,f,g⟩ := (d.joins a y).mp (h.adjacent.mpr ⟨ya,yb,.inl e⟩)
      rcases l _ f (by unfold wants; rw [g]; exact e) with w|w
      · exact .inl (use z g w)
      exact .inr (.inr (.inr (.inl ⟨rfl,g.symm.trans w⟩)))
    by_cases xb : x = b
    · subst x
      obtain ⟨z,_,f,g⟩ := (d.joins a y).mp (h.adjacent.mpr ⟨ya,yb,.inr e⟩)
      rcases r _ f (by unfold wants; rw [g]; exact e) with w|w
      · exact .inl (use z g w)
      exact .inr (.inr (.inl (.inl ⟨rfl,g.symm.trans w⟩)))
    obtain ⟨z,_,f,g⟩ := (d.joins x y).mp (h.survives e xb yb)
    exact .inl (use z g ((stay _ (fun w => xa (f.symm.trans w))).trans f))
  by_cases q : two a b y
  · by_cases m : two a b x
    · have n := end_ne h.irr e
      exact .inr (.inl (by unfold two at m q; unfold pairOf; grind))
    exact (main _ _ (h.sym e) m).rev
  exact main _ _ e q

theorem lone {i : d.X} (m : d.p i = a) (f : d.s.r i = i) :
    Nonempty (Drawing G) := by
  refine restore_pendant h.sym h.irr h.graph d.spot (fun z => (h.live (d.present z)).1)
    d.flat h.choose.1 m (h.fresh d) (d.face_label i) (h.neighbor d m).2 ?_
  refine h.needed d rfl (fun _ _ => rfl) (fun _ j _ => .inl j) ?_
  intro z t _
  have w := (d.spot _ _).mpr (m.trans t.symm)
  have e := walk_in (P:=fun u => u = i) (fun x v => (congrArg d.s.r v).trans f) rfl w
  subst z
  exact .inr rfl

end Hub
end Reach.Wagner
