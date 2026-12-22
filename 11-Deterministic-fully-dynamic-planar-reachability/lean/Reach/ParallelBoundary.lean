module
public import Reach.ManyBranches

@[expose] public section

/-! An old parallel union cannot become an indivisible arm at the endpoints of its own poles. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L M : PredV (PredV E)}

theorem union_eq [Listed V] (r : joined p J k) (q : StrongParts p J k L)
    (v : parallel (rim p J) L) (l : L A) (m : Side L M) :
    rim p J (expand M) = rim p J A := by
  have s := union_poles (T:=rim p J A) q.toPartition (fun B t => by
    rw [v _ _ t l]; exact sub.refl _) m.le
  exact s.equal (Nat.le_trans (q.closed _ l).1.low (r _ (q.lift m)))

theorem saturated_rim [Listed V] (r : joined p J k) (q : StrongParts p J k L)
    (v : parallel (rim p J) L) (h : Across L A) (b : Tight p J k B) (t : Cross J A B) :
    rim p J A = rim p J B := by
  obtain ⟨M,m,rfl,_⟩ := h
  obtain ⟨D,l⟩ := m.inside
  have u := q.saturated m.le b t
  have z := q.reflect (M:=project L B) (fun _ i => i.1) (u.symm ▸ b.toSide)
  exact (union_eq r q v (m.le _ l) m).trans
    ((union_eq r q v (m.le _ l) z).symm.trans (congrArg _ u))

theorem rim_keeps (h : p e ⊑ rim p J A) : survives p J e A :=
  fun _ l => (h _ l).2

theorem crossing_grows {K} (u : J ⊑ K) (t : Cross J A B) : Cross K A B :=
  ⟨t.base,t.left,t.right,t.far.imp (fun _ w => ⟨u _ w.1,w.2⟩)⟩
variable {K : PredV E} [Listed V] [Listed E] (d : Link p J K e)
    (z : parallel (rim p K) (topNode p J K))
include d z

omit [Listed E] in
theorem Link.not_packed (a : Child p K 2 J A) (q : Node p J 2 L)
    (h : Across L A) : ¬parallel (rim p J) L := by
  intro b
  apply h.weak q
  refine ⟨(d.retained a).1,?_⟩
  intro B v t
  have j := (saturated_rim d.block q.toStrongParts b h v t).symm.trans (d.pole z a)
  have r := (d.test v).mpr (rim_keeps (by rw [j]; exact sub.refl _))
  exact a.solid.2 B r (crossing_grows d.prev t)

theorem Link.weak_old (a : Child p K 2 J A) (h : ¬strongSide p J 2 A) :
    ∃ L, Node p J 2 L ∧ Across L A ∧ serial (rim p J) L ∧ Child p K 2 A = project L A := by
  rcases d.toAdded.grouping d.block d.next d.old_bound a.below a.solid with ⟨v,_⟩|⟨L,q,o,v,l⟩
  · exact (h v).elim
  exact ⟨L,q,o,v.resolve_left (d.not_packed z a q o),l⟩

end Reach.Sep
