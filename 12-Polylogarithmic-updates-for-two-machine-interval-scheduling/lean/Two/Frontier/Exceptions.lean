module
public import Two.Frontier.Activation

@[expose] public section
namespace Two
open Keys Duo Change Agenda

/-- Local keys at one position have two sources. Store their sizes
separately even in the presence of ties. -/
def Station.delta (P : Int) (s t : Station) :=
  (t.level.base.diff s.level.base).union ((t.localMid P).diff (s.localMid P))

theorem Station.Step.localCost {P : Int} {b : Bool} {s t : Station} {q : Toll}
    (hp : 0 < P) (h : Station.Step P b s t q) :
    (s.delta P t).size+s.bill P ≤ t.bill P+Station.Toll.firstPrice q := by
  have sub := (h.notice hp).book.1.2.2
  have z : s.level.base.diff t.level.base = empty := by
    ext x; simp; exact sub x
  have f := card_split t.level.base s.level.base
  rw [z,show empty.size=0 from rfl] at f
  have := h.localMid hp
  have := card_union (t.level.base.diff s.level.base) ((t.localMid P).diff (s.localMid P))
  unfold delta bill
  omega

namespace Transition

/-- Local part of the erasure notice. The other two sources are
projections of cuts that the children have already activated. -/
def cut (P : Int) (t : Transition) (j : Nat) :=
  transmit P (fun x => (t.newR.face j).duo.f
    (through P (t.left.face j).duo (t.right.face j).duo x)) (t.dy j).cuts.base

def tips (P : Int) (b : Bool) (t : Transition) (j : Nat) :=
  let y := t.after P b j
  if j ≤ t.keep then (t.before j).delta P y
  else y.level.base.union (y.localMid P)

def issues (P : Int) (b : Bool) (t : Transition) (j : Nat) :=
  (t.cut P (j-1)).union (t.tips P b j)

def extra (P : Int) (b : Bool) (t : Transition) (i : Nat) :=
  Relay.extra i t.keep (t.issues P b) ((t.signals P b).fresh.diff (t.prior.site i).base.onSet)

variable {P z : Int} {b : Bool} {H h j i a n r : Nat} {d e : Agenda} {t : Transition}

theorem Prepared.cutBound (v : t.Prepared P b H h j d e a n) (u : r ≤ t.keep) :
    (t.cut P r).size ≤ n := by
  obtain ⟨_,_,_,_,_,w,_,y⟩ := v.events
  exact Nat.le_trans (transmit_size ..) (Nat.le_trans (y.small _ u).one (by omega))

theorem Prepared.bothBound (v : t.Prepared P b H h j d e a n) (s : 1 ≤ r) (u : r ≤ t.keep) :
    (t.issues P b r).size+(t.before r).bill P ≤ (t.after P b r).bill P+5000*n := by
  have c := v.cutBound (r:=r-1) (by omega)
  have g := (v.step s u).localCost v.old.pos
  have f := card_union (t.cut P (r-1)) (t.tips P b r)
  obtain ⟨_,_,_,_,_,w,x,y⟩ := v.events
  have := (x.small _ u).one
  have := (y.small _ u).one
  have := (y.small (r-1) (by omega)).one
  simp only [tips,ite_eq_left u,Station.Toll.firstPrice,toll,issues] at g f ⊢
  omega

theorem Prepared.birthBound (v : t.Prepared P b H h j d e a n) :
    (t.issues P b (t.keep+1)).size ≤ (t.after P b (t.keep+1)).bill P + 5000*n := by
  have c := v.cutBound (Nat.le_refl _)
  have g := card_union (t.cut P t.keep) (t.tips P b (t.keep+1))
  let y := t.after P b (t.keep+1)
  have := card_union y.level.base (y.localMid P)
  simp only [issues,tips,ite_eq_right (show ¬t.keep+1≤t.keep by omega),Nat.add_sub_cancel,
    Station.bill,y] at g this ⊢
  omega

theorem Prepared.pulse (v : t.Prepared P b H h j d e a n)
    (p : 0<t.volume d a) (s : 1 ≤ i) (u : i ≤ t.keep) :
    ((t.signals P b).fresh.diff (t.prior.site i).base.onSet).size ≤ a := by
  by_cases e : a=0
  · rw [v.stable e p,e]
    apply card_mono (t:=Keys.empty)
    intro z m
    obtain ⟨l,r⟩ := (mem_diff ..).mp m
    suffices ∀ j, i ≤ j → j ≤ d.len → z ∈ (t.prior.site j).base.onSet →
        z ∈ (t.prior.site i).base.onSet from
      (r (this _ (Nat.le_trans u v.next.stop) (Nat.le_refl _) l)).elim
    intro j
    induction j with
    | zero => intro a; omega
    | succ j ih =>
      intro h g m
      by_cases a : i=j+1
      · rw [a]; exact m
      exact ih (by omega) (by omega) (v.old.state.active _ (by omega) g z m)
  exact Nat.le_trans (card_diff ..) (Nat.le_trans (Lamp.pulse_le ..) (Nat.pos_of_ne_zero e))

theorem Prepared.saved (v : t.Prepared P b H h j d e a n)
    (p : 0<t.volume d a) (s : 1 ≤ i) (u : i ≤ t.keep) :
    Relay.allowance d t.prior.width (t.prior.bills P t.left t.right) H i+
      H*(t.extra P b i).size ≤
      Relay.allowance e (t.width d a) ((t.update P b d a).bills P t.newL t.newR) H i := by
  refine Relay.budget _ _ _ _ v.next u ?_ v.reserved ?_
    v.birthBound (v.pulse p s u)
  · intro r l h
    exact v.old.smallBill (by omega) h
  · intro r l h
    exact v.bothBound (by omega) h

end Transition
end Two
