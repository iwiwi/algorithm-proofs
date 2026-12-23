module
public import Two.Frontier.Funded

@[expose] public section
namespace Two
open Agenda Duo Change Keys

theorem Agenda.Valid.zeroTail {d : Agenda} {x : Sizes} {i k H : Nat}
    (_v : d.Valid H) (z : d.after x k = 0) (s : k<i) (u : i ≤ d.len) : d.span x i=0 := by
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (d.inside x s u) (Nat.le_of_eq z))

theorem Agenda.Valid.finalView {d : Agenda} {x : Deck} {l r : Ribbon} {P : Int}
    {b : Bool} {H k : Nat} (v : d.Valid H) (w : x.State P b H d l r)
    (z : d.after x.width k = 0) (a : k ≤ d.len) :
    (x.site d.len).base = (x.site k).base := by
  suffices ∀ i, k ≤ i → i ≤ d.len → (x.site i).base = (x.site k).base from
    this _ a (Nat.le_refl _)
  intro i s u
  induction i with
  | zero => rw [show k=0 by omega]
  | succ i ih =>
    by_cases e : k=i+1
    · rw [e]
    have h := w.blank _ (by omega) u (v.zeroTail z (by omega) u)
    rw [h]
    exact ih (by omega) (by omega)

namespace Transition

structure Calm (d : Agenda) (a : Nat) (t : Transition) : Prop where
  zero : t.volume d a=0
  cold : d.after t.prior.width t.keep=0
  left : ∀ i, i ≤ t.keep → t.newL.face i=t.left.face i ∧ t.newL.alarm i=t.left.alarm i
  right : ∀ i, i ≤ t.keep → t.newR.face i=t.right.face i ∧ t.newR.alarm i=t.right.alarm i
  newL : t.newL.face (t.keep+1)=(t.left.face t.keep).copy ∧ t.newL.alarm (t.keep+1)=0
  newR : t.newR.face (t.keep+1)=(t.right.face t.keep).copy ∧ t.newR.alarm (t.keep+1)=0

variable {P : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem Prepared.calm (v : t.Prepared P b H h j d e a n) (p : t.volume d a=0) :
    t.Calm d a := by
  obtain ⟨u,w,_,_,m,_,x,y⟩ := v.events
  have r := (Agenda.Valid.split v.old.state.charge t.keep).1
  have q := v.next.len
  have f : d.after t.prior.width t.keep+a = 0 := p
  have l₁ := x.still (by unfold arrive; omega)
  have l₂ := y.still (by unfold arrive; omega)
  have g₁ := x.packed v.next
  have g₂ := y.packed v.next
  rw [show d.arrive t.left.width t.keep u=0 by unfold arrive; omega] at g₁
  rw [show d.arrive t.right.width t.keep w=0 by unfold arrive; omega] at g₂
  have b₁ := v.left.blank _ (by omega) (by omega) g₁
  have b₂ := v.right.blank _ (by omega) (by omega) g₂
  rw [Nat.add_sub_cancel,←(l₁ _ (Nat.le_refl _)).1] at b₁
  rw [Nat.add_sub_cancel,←(l₂ _ (Nat.le_refl _)).1] at b₂
  refine ⟨p,by omega,fun i e => ⟨(l₁ i e).1.symm,(l₁ i e).2.1.symm⟩,
    fun i e => ⟨(l₂ i e).1.symm,(l₂ i e).2.1.symm⟩,
    ⟨b₁,v.left.rest (by omega) (by omega) ?_⟩,b₂,v.right.rest (by omega) (by omega) ?_⟩
  all_goals rw [Ribbon.atAge,←q,endTail]

theorem Calm.prior (_v : t.Calm d a) (u : i ≤ t.keep) :
    (t.skip d a).site i=t.prior.site i ∧ (t.skip d a).alarm i=t.prior.alarm i :=
  ⟨ite_eq_left u,ite_eq_left u⟩

theorem Calm.before (v : t.Calm d a) (u : i ≤ t.keep) :
    (t.skip d a).atRank t.newL t.newR i = t.before i := by
  simp only [Deck.atRank,Transition.before,(v.prior u).1,(v.left _ u).1,(v.right _ u).1,
    (v.prior (show i-1≤t.keep by omega)).1,(v.right (i-1) (by omega)).1]

theorem Calm.last (v : t.Calm d a) :
    (t.skip d a).atRank t.newL t.newR (t.keep+1) =
      ⟨(t.left.face t.keep).copy,(t.right.face t.keep).copy,t.right.face t.keep,
        t.prior.site t.keep,(t.prior.site t.keep).echo⟩ := by
  simp only [Deck.atRank,v.newL.1,v.newR.1,Nat.add_sub_cancel,
    (v.right _ (Nat.le_refl _)).1,skip,ite_eq_left (Nat.le_refl _),
    ite_eq_right (show ¬ t.keep+1 ≤ t.keep by omega)]

theorem Calm.shift (v : t.Calm d a) (g : Next H d e t.keep) (u : i ≤ t.keep) :
    e.after (t.skip d a).width i = d.after t.prior.width i ∧
    e.span (t.skip d a).width i = d.span t.prior.width i := by
  have y := v.zero
  unfold volume arrive at y
  have z := g.added t.prior.width a u |>.trans
    (show d.after t.prior.width i+a=d.after t.prior.width i by omega)
  exact ⟨z,by simp only [span,skip,width,renew_at _ _ _ u,z]⟩

theorem Calm.fixed (v : t.Calm d a) (g : Next H d e t.keep) (u : i ≤ t.keep) :
    e.age (t.skip d a).width i = d.age t.prior.width i := g.noShift _ u v.zero

theorem Calm.ledger (v : t.Calm d a) (g : Next H d e t.keep) (u : i ≤ t.keep) :
    t.prior.bank P b d t.left t.right i=(t.skip d a).bank P b e t.newL t.newR i := by
  rw [Deck.bank,Deck.bank,v.before u,(v.shift g u).2,(v.left i u).2,(v.right i u).2]
  rfl

end Transition
end Two
