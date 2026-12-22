module
public import Reach.HubIntervals

@[expose] public section

/-! An exposed union at a single node has precisely the old arms as its immediate children. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L M : PredV (PredV E)} (q : Node p J k L) (h : Across L A)
include q h

theorem Across.arm_inside (u : strongSide p J k B) (v : B ⊑ A) :
    ∃ D, L D ∧ B ⊑ D ∧ D ⊑ A := by
  rcases q.sits _ u with ⟨D,l,i⟩|⟨D,l,i⟩
  · obtain ⟨e,t⟩ := u.1.inside
    exact ⟨_,l,i,h.covered q.toPartition l (v _ t) (i _ t)⟩
  exact ((h.flip q.toPartition).outside q.toPartition l ((between v).trans i)).elim

theorem Across.groups (m : L B) : Child p J k A B ↔ B ⊑ A := by
  refine ⟨Child.inside,fun u => ?_⟩
  refine ⟨q.closed _ m,⟨u,fun e => h.outside q.toPartition m (e ▸ sub.refl _)⟩,?_⟩
  intro C b v c
  obtain ⟨D,l,j,_⟩ := h.arm_inside q v c.le
  obtain ⟨e,t⟩ := q.each _ m
  have i := q.unique _ _ _ l m (j _ (b _ t)) t
  exact (show C ⊑ B from i ▸ j).anti b

theorem Across.children : Child p J k A = project L A := by
  funext B; apply propext
  refine ⟨?_,fun t => (h.groups q t.1).mpr t.2⟩
  intro b
  obtain ⟨D,l,u,v⟩ := h.arm_inside q b.solid b.inside
  have r := (h.groups q l).mpr v
  have i := b.close _ u r.solid r.below
  exact ⟨i ▸ l,b.inside⟩

theorem Across.complex (t : Tight p J k A) : Sep.complex (rim p J) L k := by
  obtain ⟨M,u,rfl,w⟩ := h
  exact ⟨M,q.from_tight u.le t,w⟩

omit q h in
theorem Node.reduced [Listed E] [Listed V] (q : Node p J k L) (t : bounded p J k)
    (m : filled J) : irreducible (rim p J) L k := by
  obtain ⟨e,u⟩ := m
  obtain ⟨B,l,_⟩ := q.cover e u
  rw [q.as_hub l]
  exact Sep.reduced (q.closed _ l).rev t (q.triple _ l)

omit q in
theorem Across.flexible [Listed E] [Listed V] (q' : Node p J 2 L)
    (t : bounded p J 2) (r : joined p J 2) (u : Tight p J 2 A) :
    parallel (rim p J) L ∨ serial (rim p J) L :=
  classified (q'.joined r) q'.ceiling (q'.reduced t (u.le.nonempty u.inside)) (h.complex q' u)

end Reach.Sep
