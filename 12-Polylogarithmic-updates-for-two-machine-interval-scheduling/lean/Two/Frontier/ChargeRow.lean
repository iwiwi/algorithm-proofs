module
public import Two.Frontier.Calm

@[expose] public section
namespace Two.Transition
open Keys Duo Agenda

variable {P : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem Prepared.ledger (v : t.Prepared P b H h j d e a n)
    (p : 0<t.volume d a) (s : 1 ≤ i) (l : i ≤ t.keep) :
    t.prior.bank P b d t.left t.right i + t.fee P b i ≤
      (t.update P b d a).bank P b e t.newL t.newR i + amp H 5 1 (t.volume d a) := by
  obtain ⟨_,_,_,_,_,_,x,y⟩ := v.events
  have z : 0 < e.span (t.update P b d a).width i :=
    Nat.le_trans (v.hot p l) (Nat.le_add_left ..)
  exact (v.step s l).transfer v.old.pos v.old.large (v.tollAt l) p z (x.emit i s l) (y.emit i s l)

theorem Prepared.charge (v : t.Prepared P b H h j d e a n) :
    t.prior.score P b H (layer j b) d t.left t.right +
      t.bill P b H (layer j b) d a ≤
    (t.send P b d a).score P b H (layer j b) e t.newL t.newR := by
  have q : (t.send P b d a).width = d.renew t.prior.width t.keep a := by unfold send; split <;> rfl
  unfold Deck.score bill
  rw [q]
  apply Agenda.Next.paid v.old.large v.next v.old.fits
  · intro p i s l
    change 0<t.volume d a at p
    rw [send,ite_eq_right (Nat.ne_of_gt p)]
    exact v.ledger p s l
  · intro z i _ u
    change t.volume d a=0 at z
    rw [send,ite_eq_left z]
    exact (v.calm z).ledger v.next u

theorem Prepared.advance (v : t.Prepared P b H h j d e a n)
    (w : 0<t.volume d a → t.finalMarks P b) :
    (t.send P b d a).Local P b H h j e t.newL t.newR ∧
    (t.prior.ribbon P b).Alter P H (h+1) d t.keep a n
      ((t.send P b d a).ribbon P b) (t.flash P b d a) := by
  refine ⟨⟨v.old.pos,v.old.large,v.old.len,v.next.live,v.left,v.right,?_⟩,?_⟩
  · unfold send
    split
    next z => exact v.sleeping (v.calm z)
    next z => exact v.run (w (Nat.pos_of_ne_zero z)) (Nat.pos_of_ne_zero z)
  · unfold send flash
    split
    next z => exact v.silent (v.calm z)
    next z => exact v.alter (Nat.pos_of_ne_zero z)

theorem Prepared.tail (v : t.Prepared P b H h j d e a n) (z : t.volume d a=0) :
    ((t.send P b d a).site e.len).base = (t.prior.site d.len).base := by
  rw [send,ite_eq_left z,v.next.len,skip]
  simp only [ite_eq_right (show ¬t.keep+1 ≤ t.keep by omega)]
  exact (v.old.live.finalView v.old.state (v.calm z).cold v.next.stop).symm

theorem Prepared.last (v : t.Prepared P b H h j d e a n) (p : 0<t.volume d a) :
    ((t.send P b d a).site e.len).base = (t.born P b Site.unit).base := by
  simp only [send,ite_eq_right (Nat.ne_of_gt p),v.next.len,update,build]
  rfl

theorem Prepared.localFee (_v : t.Prepared P b H h j d e a n)
    (p : 0<t.volume d a) (s : 1 ≤ i) (l : i ≤ t.keep) :
    t.fee P b i ≤ t.bill P b H (layer j b) d a := by
  unfold volume at p
  rw [bill,payment,ite_eq_right (Nat.ne_of_gt p)]
  exact Nat.le_trans (portion_mem _ s l) (Nat.le_add_right ..)

theorem opening (P : Int) (b : Bool) (H j : Nat) (d : Agenda) (a : Nat) (t : Transition) :
    amp H 16 0 (group H j (t.volume d a)) ≤ t.bill P b H j d a := by
  rw [bill,payment,volume]
  split
  next z => rw [z,group_zero]; exact Nat.le_refl _
  exact Nat.le_add_left ..

end Two.Transition
