module
public import Two.Frontier.Inherited

@[expose] public section
namespace Two.Transition
open Keys Duo Change Agenda

variable {P : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem Prepared.active (v : t.Prepared P b H h j d e a n)
    (s : 1 < i) (u : i ≤ t.keep+1) :
    (∀ z ∈ (t.sites P b i).base.onSet, z ∈ (t.sites P b (i-1)).base.onSet) ∧
    (∀ z ∈ (t.sites P b i).edge.data.watched, z ∈ (t.sites P b (i-1)).base.onSet) := by
  refine ⟨?_,v.watch s u⟩
  intro z m
  by_cases q : i ≤ t.keep
  · have x := v.old.state.active _ s (Nat.le_trans q v.next.stop)
    rw [trigger P b (by omega) q] at m
    rcases (mem_union ..).mp m with r|r
    · rw [trigger P b (by omega) (show i-1≤t.keep by omega)]
      cases i with
      | zero => contradiction
      | succ i => exact (mem_union ..).mpr (.inl (Relay.act (t.signals P b) _ q x r))
    exact v.raw s q r
  rw [trigger P b (by omega) (show i-1≤t.keep by omega)]
  rw [show i = t.keep+1 by omega,build] at m
  rw [show i = t.keep+1 by omega,Nat.add_sub_cancel]
  exact (mem_union ..).mpr (.inl (Relay.atEnd (t.signals P b) _ (.inr m)))

theorem Prepared.peer (v : t.Prepared P b H h j d e a n) (w : t.finalMarks P b)
    (s : 1 ≤ i) (u : i ≤ t.keep+1) :
    ((t.sites P b i).face P b).Peer P ((t.sites P b (i-1)).face P b) := by
  have z := v.all w s u
  have a := v.older (i:=i-1) (by omega)
  have c := Nat.le_trans u (Nat.le_of_eq v.next.len.symm)
  have min := Nat.le_trans (Nat.sub_le i 1) c
  have l := v.left.ok _ c
  have r := v.right.ok _ c
  have pl := v.left.ok _ min
  have pr := v.right.ok _ min
  have h := v.left.link _ s c
  have k := v.right.link _ s c
  refine z.2.peer v.old.pos l r pl pr h k z.1.fits a.2.1 z.1.own a.1 ?_
    a.2.2.1 a.2.2.2 (by
      by_cases h : i≤t.keep
      · rw [stay P b s h,renew]
        exact fun _ m => (mem_union ..).mpr (.inr m)
      rw [show i=t.keep+1 by omega,build,Nat.add_sub_cancel]
      exact fun _ => id)
  by_cases t₀ : i=1
  · rw [show i-1=0 by omega,start]
    exact Site.unit_above v.old.pos z.1.own
  have e := v.active (b:=b) (by omega) u
  exact Site.older v.old.pos l r pl pr h k z.2 z.1.fits a.2.1 e.1
    (fun _ m => e.2 _ ((mem_union ..).mpr (.inr m)))

theorem Prepared.activeCost (v : t.Prepared P b H h j d e a n)
    (p : 0<t.volume d a) (s : 1 ≤ i) (u : i ≤ e.len) :
    H*(t.sites P b i).base.spill.size ≤
      Relay.allowance e (t.width d a) ((t.update P b d a).bills P t.newL t.newR) H i := by
  have l := v.next.len
  by_cases h : i ≤ t.keep
  · have g := Nat.mul_le_mul_left H (v.spill s h)
    rw [Nat.mul_add] at g
    exact Nat.le_trans g (Nat.le_trans
      (Nat.add_le_add_right (v.old.state.allowance i s (Nat.le_trans h v.next.stop)) _)
      (v.saved p s h))
  rw [show i = t.keep+1 by omega,build]
  have g := Nat.mul_le_mul_left H (Nat.le_trans (Lamp.spill_le (t.born P b (t.sites P b t.keep)).base) (Lamp.pulse_le ..))
  rw [Nat.mul_one] at g
  exact Nat.le_trans g (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

end Two.Transition
