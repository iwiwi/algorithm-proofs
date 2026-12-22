module
public import Reach.Route

@[expose] public section

/-! End-to-end combinatorial snapshot theorem, including online recourse
and loads. The RAM construction time for a transition is not part of
this theorem. The witnesses to the transition are chosen on the current
state and one arriving edge only. -/
namespace Reach.Decrement
open Flux

variable {P V E : Type} {d : Ends V E} {p : Ends P E} {L : List E}
  {R : Nat} {U : List P} {W : List V}

def Fits (p : Ends P E) (L : List E) (w : Nat) (s : State V E) : Prop :=
    Acyclic p (tree L s) ∧
    (∀ e, tree L s e → surviving L s e) ∧
    (∀ e, surviving L s e → Path (links p (tree L s)) (p e).1 (p e).2) ∧
    (∀ e, surviving L s e →
      Path (Boundary.travel p (fun t => tree L s t ∧ load p L s t e)) (p e).1 (p e).2) ∧
    ∀ t, tree L s t → Budget (load p L s t) w

/-- Also for an arbitrary vertex partition, including one in a new
embedding, with an arbitrary collection of new edges charged separately. -/
theorem exposure {w k j : Nat} {s : State V E} (h : Fits p L w s)
    (D : P → Bool) (extra : PredV E)
    (few : Budget (fun e => tree L s e ∧ Boundary.cut p D e) k)
    (small : Budget extra j) :
    Budget (fun e => (surviving L s e ∨ extra e) ∧ Boundary.cut p D e) (k*w+j) :=
  Boundary.exposed p D _ _ _ _ _ _ _ h.2.2.2.1 h.2.2.2.2 few small

variable [DecidableEq V] [DecidableEq P] [DecidableEq E] [Inhabited E]

theorem snapshot (map : Sphere p d L U W) (sub : Cubic p L)
    (positive : 0 < R) :
    ∃ (initial : State V E) (next : State V E → E → State V E) (inv : State V E → Prop),
      inv initial ∧ (∀ e, ¬initial.X e) ∧
      (∀ s, inv s → Fits p L (1 + W.length/R + 2*R) s) ∧
      (∀ s e, inv s → e ∈ L → inv (next s e) ∧ Advance L s (next s e) e) := by
  classical
  obtain ⟨r,_⟩ := map.faces.root
  obtain ⟨level,F,s,le,h,empty⟩ := start map sub positive r
  let inv := Valid d L F r level R
  have can (u : State V E) (e : E) : ∃ t, inv u → e ∈ L → inv t ∧ Advance L u t e := by
    by_cases ok : inv u ∧ e ∈ L
    · obtain ⟨t,v,g⟩ := update ok.1 ok.2
      exact ⟨t,fun _ _ => ⟨v,g⟩⟩
    · exact ⟨u,fun a b => False.elim (ok ⟨a,b⟩)⟩
  let next := fun u e => Classical.choose (can u e)
  refine ⟨s,next,inv,h,empty,?_,fun u e => Classical.choose_spec (can u e)⟩
  intro u v
  refine ⟨forest v map,subset _ _,spanning v map,route v map,?_⟩
  intro t m
  have small : F.length ≤ W.length/R := (Nat.le_div_iff_mul_le positive).mpr
    (by rw [Nat.mul_comm]; exact le)
  exact (budget v map t m).sub (by omega) (fun _ z => z)

end Reach.Decrement
