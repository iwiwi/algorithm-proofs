module
public import Reach.MaximalBanks

@[expose] public section

/-! The frontier after insertion into a rigid root groups only the residual arms at one node. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}
variable {K : PredV E} {L M : PredV (PredV E)}
variable [Listed V] [Listed E] (d : Link p J K e) (z : ¬parallel (rim p K) (topNode p J K))
include d z

omit z [Listed E] in
theorem Link.retained (a : Child p K 2 J A) : Tight p J 2 A ∧ survives p J e A := by
  have u := d.toAdded.origin a.solid.1 a.below
  exact ⟨u,(d.test u).mp a.solid.1⟩

omit z [Listed E] in
theorem Link.preferred (a : Child p K 2 J A) (b : Bank p J e B) (l : B ⊑ A) :
    B = A ∨ (¬strongSide p J 2 A ∧ Child p J 2 A B) := by
  have w := d.retained a
  by_cases u : strongSide p J 2 A
  · exact .inl (b.stop _ u w.2 l).symm
  have neq : B ≠ A := fun eq => u (eq ▸ b.solid)
  exact .inr ⟨u,b.solid,⟨l,neq⟩,fun _ n s h => b.stop _ s (w.2.sub h.le) n⟩

theorem Link.front (b : Bank p J e B) :
    ∃ A, Child p K 2 J A ∧ (B = A ∨ (¬strongSide p J 2 A ∧ Child p J 2 A B)) := by
  obtain ⟨A,a,l⟩ := d.toAdded.envelope d.block d.next d.pair d.live d.many z
    (proper_of b.solid.1.le b.solid.1.outside) ((d.test b.solid.1).mpr b.keep)
  exact ⟨A,a,d.preferred a b l⟩

theorem Link.bank (a : Child p K 2 J A) (h : strongSide p J 2 B)
    (b : B = A ∨ (¬strongSide p J 2 A ∧ Child p J 2 A B)) : Bank p J e B := by
  have u : B ⊑ A := b.elim (fun e => e ▸ sub.refl _) (fun w => w.2.inside)
  refine ⟨h,(d.retained a).2.sub u,?_⟩
  intro C v w m
  have y := d.preserves z v w
  obtain ⟨f,i⟩ := h.1.inside
  have c := a.subordinate y ⟨v.1.le,fun t => v.1.outside.elim (fun _ k => k.2 (t.symm ▸ k.1))⟩
    (d.toAdded.rootSide d.pair d.live).1.outside (u _ i) (m _ i)
  rcases b with rfl|⟨n,l⟩
  · exact c.anti m
  exact l.close _ m v ⟨c,fun e => n (e ▸ v)⟩

theorem Link.collapse (a : Child p K 2 J A) (u : ¬strongSide p J 2 A) :
    ∃ L, Node p J 2 L ∧ exposed p e L ∧ Across L A ∧
      (parallel (rim p J) L ∨ serial (rim p J) L) ∧ Child p K 2 A = project L A := by
  rcases d.toAdded.grouping d.block d.next d.old_bound a.below a.solid with ⟨h,_⟩|⟨L,q,t,f,g⟩
  · exact (u h).elim
  refine ⟨L,q,?_,t,f,g⟩
  obtain ⟨e,m⟩ := a.member
  obtain ⟨B,l,h⟩ := q.cover e (a.inside _ m)
  have b := (t.groups q l).mpr (t.covered q.toPartition l m h)
  obtain ⟨M,j,k,w⟩ := d.home z (d.bank z a b.solid (.inr ⟨u,b⟩))
  rwa [q.unique_at l j w]

end Reach.Sep
