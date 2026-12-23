module
public import Two.Frontier.Connection

@[expose] public section

variable {δ : Nat}
namespace Two
open Agenda

def Deck.Clean (P : Int) (d : Agenda) (x : Deck) :=
  ∀ i, i ≤ d.len → clean P (x.site i).base.cap

namespace Transition
variable {P : Int} {b : Bool} {d e : Agenda} {H h j n a : Nat} {t : Transition}

theorem Prepared.clean (v : Prepared P b H h j d e a n t)
    (y : t.prior.Clean P d) (m : Two.clean P t.point) :
    (t.send P b d a).Clean P e := by
  intro i r
  have u := v.next
  have e₀ := u.len
  rw [send]
  split
  · rw [skip]
    by_cases z : i≤t.keep
    · simp only [ite_eq_left z]; exact y _ (Nat.le_trans z u.stop)
    simp only [ite_eq_right z]; exact y _ u.stop
  have q : Two.clean P none := ⟨Int.le_refl _,v.old.pos⟩
  change Two.clean P (t.sites P b i).base.cap
  by_cases z : i=0
  · rw [z,start]; exact q
  by_cases l : i≤t.keep
  · rw [stay P b (by omega) l]; exact q
  rw [show i=t.keep+1 by omega,build]
  change Two.clean P (Two.active b t.point)
  cases b
  · exact q
  exact m

theorem Prepared.fit {m : Nat} (v : Prepared P b H h j d e a n t)
    (f : t.bill P b H (layer j b) d a ≤ m) :
    Machine.affordable (t.prior.ribbon P b) ((t.send P b d a).ribbon P b) (t.flash P b d a)
      t.keep m := by
  apply Machine.affordable.mono _ f
  by_cases z : t.volume d a=0
  · apply Machine.affordable.fixed (r:=0) _ (by rw [Nat.mul_zero]; exact Nat.zero_le _)
    intro i u
    simp only [Machine.postage,flash,send,ite_eq_left z,Deck.ribbon,skip,ite_eq_left u]
    exact Nat.le_of_eq (Machine.unchangedFee _)
  unfold Machine.affordable
  simp only [flash,send,ite_eq_right z]
  have q : Machine.postage (t.prior.ribbon P b) ((t.update P b d a).ribbon P b) (t.notes P b) 0=0 := by
    simp only [Machine.postage,Deck.ribbon,update,notes,ite_true,v.old.state.unit,start]
    exact Machine.unchangedFee _
  unfold volume at z
  rw [q,Nat.zero_add,bill,payment,ite_eq_right z]
  apply Nat.le_trans _ (Nat.le_add_right ..)
  apply portion_le
  intro i s l
  rw [Machine.postage,notes,ite_eq_right (Nat.ne_of_gt s)]
  exact Machine.messageBound v.old.pos (v.step s l)

theorem Prepared.factors (v : Prepared P b H h j d e a n t) :
    t.newL.width e.len + t.newR.width e.len ≤ t.volume d a := by
  have w := v.split v.next.live.positive (Nat.le_refl _)
  rw [width,v.next.len,renew_end] at w
  rw [v.next.len]; exact w

end Transition
namespace Machine

structure Desk (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int) (b : I → Bool)
    (H h j : I → Nat) (d e : I → Agenda) (a n : I → Nat) (t : I → Transition) where
  test : Test δ D (fun i => b i=true)
  mark : SignalRead δ D (fun i => (t i).point)
  prev : DeckRead δ D P b d (fun i => (t i).prior)
  clean : ∀ i, (t i).prior.Clean (P i) (d i)
  done : ∀ i, (t i).Prepared (P i) (b i) (H i) (h i) (j i) (d i) (e i) (a i) (n i)
  left : Connection δ 0 D m P H h j d e (fun i => (t i).keep) (fun i => (t i).left)
    (fun i => (t i).newL) (fun i => (t i).dx)
  right : Connection δ 0 D m P H h j d e (fun i => (t i).keep) (fun i => (t i).right)
    (fun i => (t i).newR) (fun i => (t i).dy)
  pay : ∀ i, (t i).bill (P i) (b i) (H i) (Two.layer (j i) (b i)) (d i) (a i) ≤ m i

variable {I J : Type} {D : Context I} {E : Context J} {g : J → I}
  {P : I → Int} {b : I → Bool} {d e : I → Agenda} {m H h j n a k : I → Nat} {t : I → Transition}

def Desk.atCtx (v : Desk δ D m P b H h j d e a n t) (z : Access E D g) :
    Desk δ E (fun i => m (g i)) (fun i => P (g i)) (fun i => b (g i)) (fun i => H (g i))
      (fun i => h (g i)) (fun i => j (g i)) (fun i => d (g i)) (fun i => e (g i))
      (fun i => a (g i)) (fun i => n (g i)) (fun i => t (g i)) :=
  ⟨v.test.atCtx z,v.mark.atCtx z,v.prev.atCtx z,fun _ => v.clean _,fun _ => v.done _,
    v.left.atCtx z,v.right.atCtx z,fun _ => v.pay _⟩

def Desk.per (v : Desk δ D m P b H h j d e a n t) : Period δ D P := v.left.start.perm

theorem Desk.count (v : Desk δ D m P b H h j d e a n t) : Poly D (fun i => (t i).keep) :=
  v.prev.clock.mono (fun i => (v.done i).next.stop)

theorem shiftedTotal (f : Sizes) (k : Nat) :
    portion 0 (fun i => f (i-1)) k ≤ f 0 + portion 0 f k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    suffices portion 0 (fun i => f (i-1)) (k+1) = f 0 + portion 0 f k by
      rw [this,portion_succ _ (Nat.zero_le _)]
      omega
    clear ih
    induction k with
    | zero => rw [portion_succ _ (Nat.zero_le _),Nat.add_sub_cancel]; simp [portion]
    | succ k ih =>
      rw [portion_succ _ (Nat.zero_le _),ih,portion_succ f (Nat.zero_le _),
        Nat.add_sub_cancel,Nat.add_assoc]

end Machine

namespace Transition
open Machine

/-- Work charged to this position, including all three child messages. -/
def invoice (P : Int) (b : Bool) (t : Transition) (i : Nat) :=
  if i = 0 then 0 else
    t.fee P b i + postage t.left t.newL t.dx i + postage t.right t.newR t.dy i +
    postage t.right t.newR t.dy (i-1)

def pairedFee (P : Int) (b : Bool) (t : Transition) (i : Nat) :=
  t.invoice P b i + t.invoice P b (i-1)

theorem basicFee {P : Int} {b : Bool} {t : Transition} {i : Nat} (s : 1 ≤ i) :
    t.fee P b i ≤ t.invoice P b i := by
  rw [invoice,ite_eq_right (Nat.ne_of_gt s)]
  omega

theorem totalFee {P : Int} {b : Bool} {t : Transition} {H j a m : Nat} {d : Agenda}
    (w : 0 < t.volume d a) (p : t.bill P b H j d a ≤ m)
    (l : affordable t.left t.newL t.dx t.keep m)
    (r : affordable t.right t.newR t.dy t.keep m) :
    portion 0 (t.pairedFee P b) t.keep ≤ 8*m := by
  unfold volume at w
  rw [bill,payment,ite_eq_right (Nat.ne_of_gt w)] at p
  have g : portion 0 (t.invoice P b) t.keep ≤ 4*m := by
    have y := shiftedTotal (postage t.right t.newR t.dy) t.keep
    have k := portion_eq (f:=t.invoice P b) (g:=fun i => t.fee P b i +
        postage t.left t.newL t.dx i + postage t.right t.newR t.dy i +
        postage t.right t.newR t.dy (i-1)) (i:=0) (j:=t.keep)
      (fun i u _ => ite_eq_right (Nat.ne_of_gt u))
    rw [k,portion_add,portion_add,portion_add]
    unfold affordable at *
    omega
  have y := shiftedTotal (t.invoice P b) t.keep
  rw [show t.invoice P b 0=0 from rfl] at y
  unfold pairedFee
  rw [portion_add]; omega

end Transition
namespace Machine

variable {I : Type} {D : Context I} {P : I → Int} {b : I → Bool}
  {d e : I → Agenda} {m H h j n a k : I → Nat} {t : I → Transition}

theorem Desk.sum (v : Desk δ D m P b H h j d e a n t)
    (w : ∀ i, 0<(t i).volume (d i) (a i)) :
    Budget D m (fun i => portion 0 ((t i).pairedFee (P i) (b i)) (t i).keep) :=
  Budget.enough (Poly.fixed D 8)
    (fun i => Transition.totalFee (w i) (v.pay i) (v.left.paid i) (v.right.paid i))

def Desk.step {γ : Nat} {price : I → Nat} (v : Desk δ D m P b H h j d e a n t)
    (c : Word δ D (fun i => k i))
    (s : ∀ i, 1 ≤ k i) (u : ∀ i, k i ≤ (t i).keep) (le : δ+1 ≤ γ)
    (paid : ∀ i, (t i).invoice (P i) (b i) (k i) ≤ price i) :
    Bench γ D price P b (fun i => (t i).before (k i)) (fun i => (t i).after (P i) (b i) (k i))
      (fun i => (t i).toll (k i)) := by
  have z (i : I) := Nat.le_trans (u i) (v.done i).next.stop
  have l := v.prev.pick (l:=fun i => (t i).left) (r:=fun i => (t i).right) (H:=H)
    (fun i => (v.done i).old.state) c z
  have bound (i : I) := Nat.le_trans (Transition.basicFee (s i)) (paid i)
  have pos (i : I) : 1 ≤ price i := Nat.le_trans
    (Nat.le_trans (Nat.le_add_left ..) (((v.done i).step (s i) (u i)).volume (v.done i).old.pos))
    (bound i)
  refine ⟨v.per.raiseTo γ (by omega),v.test.raiseTo γ (by omega),l.raiseTo γ (by omega),
    fun i => v.clean i _ (z i),fun i => (v.done i).step (s i) (u i),Budget.le bound,
    v.left.get c u le pos ?_,v.right.get c u le pos ?_,
    v.right.get (c.natSub (m:=fun _ => 1) (Word.int _ 1))
      (fun i => Nat.le_trans (Nat.sub_le ..) (u i)) le pos ?_⟩
  all_goals
    apply Budget.le
    intro i
    have h := paid i
    rw [Transition.invoice,ite_eq_right (Nat.ne_of_gt (s i))] at h
    omega

end Machine
end Two
