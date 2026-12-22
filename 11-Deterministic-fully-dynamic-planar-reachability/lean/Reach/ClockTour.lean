module
public import Reach.ClockEntries

@[expose] public section

/-! All ranked occurrences have distinct keys. For a directed tree edge the inside test holds for every one of the three occurrence types. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {B : State} {H : Wave.Arcs}
namespace Second
variable (t : Second A E B H)
include t

variable {side : Back A E → Bool} {k : Rank} {m j : Nat}

theorem exact (l : Occ A E B side x y m) (q : Occ A E B side u v j) (h : m=j) :
    x=u ∧ y=v := by
  cases l with
  | down a =>
    cases q with
    | down b => cases t.first_inj h; exact ⟨rfl,rfl⟩
    | up => exact False.elim (disjoint _ _ _ h)
    | @incoming e _ _ => exact False.elim (t.disjoint_first a e _ _ h)
  | up p =>
    cases q with
    | down => exact False.elim (disjoint _ _ _ h.symm)
    | up u => exact t.last_inj p u h
    | @incoming e _ _ => exact False.elim (t.disjoint_last _ e _ _ h)
  | @incoming e _ p =>
    cases q with
    | down b => exact False.elim (t.disjoint_first b e _ _ h.symm)
    | up => exact False.elim (t.disjoint_last _ e _ _ h.symm)
    | @incoming f _ _ =>
      have v := t.bias_inj (e:=e) (f:=f) (Slots.equal Slots.bias_cap Slots.bias_cap h).2
      subst f; exact ⟨rfl,rfl⟩

theorem occupied (p : has A z) (q : Occ A E B side x y j) :
    anc A z x ↔ first B (real z) < j ∧ j ≤ last B (real z) := by
  cases q with
  | down a =>
    exact (t.ancestor (x:=z) (t.g.from_arm a)).symm.trans
      (t.forest.slot_child (t.nodes p) (t.edge a)).symm
  | up w =>
    exact (t.ancestor (x:=z) w.1).symm.trans
      (t.forest.slot_parent (t.nodes p) (t.nodes w.1)).symm
  | @incoming e x v =>
    exact (t.ancestor (x:=z) (t.g.returns e).first).symm.trans
      (t.forest.slot_insert (t.nodes p) (t.child_real v.1) (side e) (t.stamp e)).symm

theorem contour (q : Timed A E B side k) (h : Root A r) : Tour A E r k := by
  refine ⟨⟨?_,?_⟩,t.g,h⟩
  · intro x y u v p a z
    exact t.exact (q.at_arc t.g p.2.2) (q.at_arc t.g a.2.2) z
  intro x y u v c _ p
  rw [q.child_pos t.g c,q.exit c]
  exact t.occupied c.1 (q.at_arc t.g p.2.2)

end Second

end Reach.DF
