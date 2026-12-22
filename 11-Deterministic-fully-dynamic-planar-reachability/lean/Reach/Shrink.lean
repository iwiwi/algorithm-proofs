module
public import Reach.Median

@[expose] public section

/-! A median is kept while branches are peeled. New exits have
their inside endpoint at the pivot, outside every remaining branch. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement Boundary
variable {V E : Type} {p : Ends V E} {t : PredV E} {U : List V} {X L : List E}
    {a b : Signal V} {v w y : V} {e f : E} {n k : Nat}

theorem on_branch (x : V) (m : branch p t a e v x = true) : a x = true :=
  (Bool.and_eq_true_iff.mp m).1

theorem smaller_zone [DecidableEq V] (u : Universe U)
    (q : ∀ x, b x = true → a x = true) : mass U b ≤ mass U a := by
  apply Same.smaller (u.unique.filter b)
  intro x h
  obtain ⟨l,m⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨l,q _ m⟩

theorem lower (u : Universe U) (z : Zone p t a X) : 0 < mass U a := by
  obtain ⟨x,l⟩ := z.someVertex
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨u.all x,l⟩)

theorem split_mass (ac : Acyclic p t) (h : Arm p t a v w e) (U : List V) :
    mass U a = mass U (branch p t a e w) + mass U (branch p t a e v) :=
  Thirds.partition (h.divide ac) U

theorem smaller_branch [DecidableEq V] (u : Universe U) (e : E) (v : V)
    (q : ∀ x, b x = true → a x = true) :
    mass U (branch p t b e v) ≤ mass U (branch p t a e v) := by
  apply smaller_zone u
  intro x m
  have f := Bool.and_eq_true_iff.mp m
  exact Bool.and_eq_true_iff.mpr ⟨q _ f.1,f.2⟩

namespace Arm
variable (h : Arm p t a v w e)
include h

theorem old_arm (r : Arm p t (branch p t a e w) v y f) : Arm p t a v y f :=
  ⟨h.start,on_branch _ r.stop,r.tree,r.edge⟩

theorem subset_fringe (ac : Acyclic p t) (f : E) (X : List E) :
    fringe p t (branch p t a e w) f v (e::fringe p t a e w X) ⊆ fringe p t a f v X := by
  intro j m
  obtain ⟨in',on⟩ := List.mem_filter.mp m
  rcases List.mem_cons.mp in' with rfl|n
  · rw [h.swap.gate_here ac,at_self] at on
    contradiction
  rw [gate_old n] at on
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp n).1,on⟩

variable [DecidableEq E] [DecidableEq V]
theorem preserve (s : Data p t U L) (z : Zone p t a X) (bal : Balanced p t U a X v n k) :
    Balanced p t U (branch p t a e w) (e::fringe p t a e w X) v n k := by
  intro y f r
  have sub := h.subset_fringe s.forest f X
  have few := Same.smaller ((h.swap.peel z s.forest).distinct.filter _) sub
  obtain ⟨l,q⟩ := bal y f (h.old_arm r)
  refine ⟨Nat.le_trans few l,?_⟩
  rcases q with q|⟨n',u⟩
  · exact .inl (Nat.le_trans
      (Nat.mul_le_mul_left _ (smaller_branch s.vertices _ _ (on_branch ·))) q)
  · exact .inr ⟨n',Nat.eq_zero_of_le_zero (Nat.le_trans few (Nat.le_of_eq u))⟩

end Arm
end Reach.Centre
