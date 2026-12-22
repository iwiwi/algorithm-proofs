module
public import Reach.RailBranch

@[expose] public section

/-! At the leaf the only explicit edges are spokes. At an internal node they are precisely the links connecting distinct children. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

variable [DecidableEq V] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem extra_spoke :
    extra p v j S T k i (.inl w) ↔ k = 0 ∧ idAt v S T k (site p w) = i := by
  rw [g.extra_iff,kept_spoke g.tower.table.vertex g.tower.table.name,at_cell]
  constructor
  · rintro ⟨l,q|q⟩
    · exact ⟨q,l⟩
    have v := q (idAt v S T (k-1) (site p w))
    rw [kept_spoke g.tower.table.vertex g.tower.table.name,at_cell.mpr rfl] at v
    contradiction
  exact fun ⟨a,b⟩ => ⟨b,.inl a⟩

theorem extra_link (w : Dart E) :
    extra p v j S T k i (.inr w.1) ↔ k ≠ 0 ∧
      idAt v S T k (site p w) = i ∧ idAt v S T k (site p (twin w)) = i ∧
      idAt v S T (k-1) (site p w) ≠ idAt v S T (k-1) (site p (twin w)) := by
  rw [g.extra_iff,kept_link g.tower.table.vertex g.tower.table.name w,Bool.and_eq_true_iff,
    at_cell,at_cell]
  constructor
  · rintro ⟨⟨l,r⟩,m⟩
    have ne : k ≠ 0 := by
      rintro rfl
      rw [Tower.leaf] at l r
      have d := g.tower.table.vertex (l.trans r.symm)
      have := g.simple w.1
      rcases w with ⟨e,b⟩
      cases b
      · exact this d
      exact this d.symm
    refine ⟨ne,l,r,fun e => ?_⟩
    have z := (m.resolve_left ne) (idAt v S T (k-1) (site p w))
    rw [kept_link g.tower.table.vertex g.tower.table.name w,at_cell.mpr rfl,
      at_cell.mpr e.symm] at z
    contradiction
  rintro ⟨_,l,r,n⟩
  refine ⟨⟨l,r⟩,.inr (fun t => ?_)⟩
  rw [kept_link g.tower.table.vertex g.tower.table.name w]
  apply Bool.eq_false_iff.mpr
  intro m
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp m
  exact n ((at_cell.mp a).trans (at_cell.mp b).symm)
end Base

end Reach.Rails
