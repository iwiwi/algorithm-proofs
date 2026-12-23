module
public import Two.Frontier.JourneyRun

@[expose] public section

namespace Two.Machine
open Cell Orchard Agenda

variable {I : Type} {D : Context I} {a : I → Walk} {f : I → Orchard}

def Journey.leaf (v : Journey 0 D a f) (h : ∀ i, 0<(a i).volume (f i))
    (u : ∀ i, (a i).src.h=0) :
    Work 3 D (fun i => (a i).cost (f i)) (fun i => shipment (a i) (f i)) := by
  have z := v.state.pin (fun i => (v.valid i).ok.valid) u
  have y := v.nav.spot u
  have g (i : I) := (v.valid i).good.leaf (u i)
  have b (i : I) : 0<(a i).d.arrive (f i).twig.width (a i).k (a i).w.mass := by
    rw [(g i).2.2.2]; exact h i
  have q (i : I) := (v.valid i).tick
  have p (i : I) := (v.valid i).fit (h i)
  have m (i : I) := (v.valid i).base
  have z₂ (i : I) : 2*(a i).src.H ≤ (a i).src.H^2*(2*(a i).cost (f i)) := by
    rw [Nat.mul_comm 2 (a i).src.H]
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (v.valid i).ok.valid.large.pos)
      (Nat.le_mul_of_pos_right _ (m i))
  have c (i : I) : (a i).trans (f i)=(a i).bottom (f i).head (f i).twig := by
    conv => lhs; arg 2; rw [(g i).1]
    rw [Walk.trans]
  have k (i : I) := Zone.bottom (u i)
  have pz := z.raiseTo 1
  have sy := y.raiseTo 1
  have change := pz.change sy v.noChange v.keep.next q b
  have post := pz.mail (fun i => (a i).dst.jobs) (fun i => (a i).e) (fun i => (a i).w.mass)
    v.noChange v.keep.next (fun i => (q i).stop)
  have empty : Fast 1 D (fun i => mail Ribbon.nil Ribbon.nil (fun _ => Notice.quiet) (a i).k) :=
    quietMail v.keep (v.state.clock.mono fun i => (q i).stop) (fun _ _ _ => ⟨rfl,rfl⟩)
  apply Fast.freeze (((change.both post).both (empty.raiseTo 3)).raiseTo 3)
  intro E e payload
  apply (v.atCtx e).build h _ _ m
    (fun i => (v.valid i).main (m i) (Nat.le_trans (Nat.le_add_left ..) (p i)))
  · have r (i : I) : ((a i).next (f i)).rest (a i).dst (a i).e =
        pins (a i).e ((a i).token (f i).twig) := by
      conv => lhs; arg 3; arg 2; rw [(g i).1]
      rw [Walk.next_leaf]; rfl
    simp only [r]
    exact payload.left.left.raiseTo 3
  · simp only [Dispatch,c,fun i => (k i).2.1,fun i => (k i).2.2]
    exact (z.atCtx e).connect (y.atCtx e) (v.keep.atCtx e) q b
      (fun i => (a i).w.low) (fun i => (v.valid i).ok.same) (fun i => (a i).w.wide (u i)) z₂
      payload.left.left payload.left.right
  · simp only [Dispatch,c,fun i => (k i).2.1,fun i => (k i).2.2]
    exact Connection.nil (v.nav.per.atCtx e) (v.keep.atCtx e) q (v.state.clock.atCtx e)
      (fun i => Nat.mul_pos (Nat.pow_pos (v.valid i).ok.valid.large.pos) (Nat.mul_pos (by decide) (m i))) payload.right

def Journey.branch (v : Journey 0 D a f) (h : ∀ i, 0<(a i).volume (f i))
    (u : ∀ i, 0<(a i).src.h)
    (s : Fast 0 D (fun i => pair
      (shipment ((a i).kid false) ((f i).kid false)) (shipment ((a i).kid true) ((f i).kid true)))) :
    Work 3 D (fun i => (a i).joinCost (f i)) (fun i => shipment (a i) (f i)) := by
  have g (i : I) := (v.valid i).good.branch (u i)
  have c (i : I) : (a i).trans (f i)=(a i).branch (f i).head ((f i).kid false) ((f i).kid true)
      (((a i).kid false).run ((f i).kid false)) (((a i).kid true).run ((f i).kid true)) := by
    conv => lhs; arg 2; rw [g i]
    rw [Walk.trans]
  have m (i : I) : 1≤(a i).joinCost (f i) :=
    Walk.joinPos ..
  have p (i : I) : 1≤(a i).src.H^2*(2*(a i).joinCost (f i)) :=
    Nat.mul_pos (Nat.pow_pos (v.valid i).ok.valid.large.pos) (Nat.mul_pos (by decide) (m i))
  apply v.build h _ _ m (fun i => (v.valid i).main (m i)
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))))
  · apply ((s.left.left.both s.right.left).raiseTo _ (by omega)).eq
    intro i
    conv => rhs; arg 3; arg 2; rw [g i]
    rw [Walk.next_node]; rfl
  · simp only [Dispatch,c]
    exact v.connect u false s.left p (fun i => (v.valid i).main (m i)
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)))
  · simp only [Dispatch,c]
    exact v.connect u true s.right p (fun i => (v.valid i).main (m i)
      (Nat.le_add_left ..))

end Two.Machine
