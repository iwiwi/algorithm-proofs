module
public import Reach.RootSource
public import Reach.Snapshot

@[expose] public section

/-! Separate the small common set of horizontal edges from every fundamental cut. A frontier pays for this set only once. -/
namespace Reach.Decrement
open Flux Portal Boundary
variable {P V E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r : V} {level : V → Nat} {R : Nat} {s : State V E} {U : List P} {W : List V}

def cheap (p : Ends P E) (L F : List E) (s : State V E) (t e : E) :=
  load p L s t e ∧ e ∉ F

variable [DecidableEq V] [DecidableEq P]

theorem cheap_budget (h : Valid d L F r level R s) (map : Sphere p d L U W)
    (t : E) (m : tree L s t) : Budget (cheap p L F s t) (1 + 2*R) := by
  let x := (d t).1
  let y := (d t).2
  let c := side p (tree L s) t
  have edge : whole d L x y := ⟨t,m.1,.inl rfl⟩
  have dual : DualSeparation s.A s.f x y s.tag [t] (cheap p L F s t) := by
    rintro e ⟨⟨⟨k,alive⟩,hit⟩,out⟩ nt
    have diff : e ≠ t := fun eq => nt (List.mem_singleton.mpr eq)
    have miss : ¬tree L s e := fun u => by rw [except p _ _ _ u diff] at hit; contradiction
    have sel := marked h k alive out miss
    exact must_drop h map c k sel hit (fun g => g (s.f x) = g (s.f y)) (by
      intro g eq a present inCut
      have l : a=t := by
        by_cases w : a=t
        · exact w
        rw [except p _ _ _ present w] at inCut; contradiction
      rw [l,delta]
      change (g (s.f x) ^^ g (s.f y)) = false
      rw [eq,Bool.xor_self])
  exact h.upper.load edge dual

def light (p : Ends P E) (L F : List E) (s : State V E) (b : Signal P) (e : E) :=
  surviving L s e ∧ e ∉ F ∧ cut p b e

theorem small_cut (h : Valid d L F r level R s) (map : Sphere p d L U W)
    (b : Signal P) {k : Nat} (few : Budget (fun t => tree L s t ∧ cut p b t) k) :
    Budget (light p L F s b) (k*(1+2*R)) := by
  classical
  obtain ⟨C,u,j⟩ := few
  let P := fun t e => tree L s t ∧ cheap p L F s t e
  have l (t) (_ : t ∈ C) : Budget (P t) (1+2*R) := by
    by_cases m : tree L s t
    · exact (cheap_budget h map t m).sub (Nat.le_refl _) (fun _ w => w.2)
    exact ⟨[],Nat.zero_le _,fun _ w => (m w.1).elim⟩
  apply (Budget.many C P l).sub (Nat.mul_le_mul_right _ u)
  rintro e ⟨a,out,diff⟩
  obtain ⟨t,⟨m,v⟩,q⟩ := find_edge b (route h map e a) diff
  exact ⟨t,j _ ⟨m,q⟩,m,v,out⟩

end Reach.Decrement
