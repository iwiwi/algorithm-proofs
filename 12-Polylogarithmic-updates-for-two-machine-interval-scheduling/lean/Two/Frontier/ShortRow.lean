module
public import Two.Frontier.Trim

@[expose] public section

variable {δ : Nat}
namespace Two
open Agenda

theorem Deck.State.repeat {P : Int} {b : Bool} {H i : Nat} {d : Agenda} {l r : Ribbon}
    {x : Deck} (v : x.State P b H d l r) (h : d.used x.width < i) (q : i ≤ d.len) :
    x.site i = (x.site (d.used x.width)).echo := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [v.blank _ (Nat.succ_pos _) q (span_empty h q),Nat.succ_sub_one]
    by_cases s : i=d.used x.width
    · rw [s]
    rw [ih (by omega) (by omega)]; rfl

theorem Transition.trim {d e : Agenda} {P : Int} {b : Bool} {H a : Nat} {t : Transition}
    (v : Next H d e t.keep) :
    e.used (t.send P b d a).width = if t.volume d a=0 then d.used t.prior.width else e.len := by
  have y : (t.send P b d a).width=d.renew t.prior.width t.keep a := by unfold send; split <;> rfl
  rw [y,v.count]; rfl

namespace Machine
open Cell Keys Duo Change

def atSite (P : Int) (b : Bool) (x : Deck) (i : Nat) := packedSite P b (x.site i)
def row (P : Int) (b : Bool) (d : Agenda) (x : Deck) :=
  rack (atSite P b x) (d.used x.width)

structure DeckRead (δ : Nat) (D : Context I) (P : I → Int) (b : I → Bool)
    (d : I → Agenda) (x : I → Deck) where
  clock : Poly D (fun i => (d i).len)
  top : Word δ D (fun i => (d i).used (x i).width)
  records : Fast δ D (fun i => row (P i) (b i) (d i) (x i))

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {b : I → Bool} {H h j k : I → Nat} {d : I → Agenda} {x : I → Deck}
  {l r : I → Ribbon}

def DeckRead.atCtx (v : DeckRead δ D P b d x) (a : Access E D e) :
    DeckRead δ E (fun i => P (e i)) (fun i => b (e i)) (fun i => d (e i)) (fun i => x (e i)) :=
  ⟨v.clock.atCtx a,v.top.atCtx a,v.records.atCtx a⟩

def DeckRead.pick (v : DeckRead δ D P b d x)
    (g : ∀ i, (x i).State (P i) (b i) (H i) (d i) (l i) (r i))
    (a : Word δ D (fun i => k i)) (t : ∀ i, k i ≤ (d i).len) :
    Fast (δ+1) D (fun i => atSite (P i) (b i) (x i) (k i)) := by
  have f : Fetch δ (δ+1) D (fun i => (d i).used (x i).width) (fun i => atSite (P i) (b i) (x i)) :=
    Fetch.rack v.records v.top (v.clock.mono (fun _ => used_le ..))
  apply ((a.leNat v.top).raiseTo _ (Nat.le_succ _)).choose
  · intro J E e r q; exact f r (a.atCtx r) q
  · intro J E e r q
    have y := f r (v.top.atCtx r) (fun _ => Nat.le_refl _)
    exact (copySite (s:=fun i => (x (e i)).site ((d (e i)).used (x (e i)).width)) y).eq
      (fun i => by rw [atSite,(g _).repeat (Nat.lt_of_not_ge (q i)) (t _)])

def DeckRead.column (v : DeckRead δ D P b d x) (p : Period δ D P) (z : Poly D h)
    (g : ∀ i, (x i).Local (P i) (b i) (H i) (h i) (j i) (d i) (l i) (r i)) (tag : ∀ i, b i=true) :
    Column δ 1 D P H (fun i => h i+1) (fun i => Two.layer (j i) (b i))
      d (fun i => (x i).ribbon (P i) (b i)) :=
  ⟨p,v.clock,z.add (.const _ 1),fun i => (g i).output (tag i),
    by
      intro J E e q n w t
      exact ((v.atCtx q).pick (H:=fun i => H (e i)) (l:=fun i => l (e i))
        (r:=fun i => r (e i)) (fun i => (g _).state) w t).left.raiseTo _ (by omega)⟩

def DeckRead.skip {t : I → Transition} {y : I → Agenda} {a : I → Nat}
    (v : DeckRead δ D P b d (fun i => (t i).prior))
    (g : ∀ i, Next (H i) (d i) (y i) (t i).keep)
    (q : ∀ i, (t i).volume (d i) (a i)=0) :
    Fast δ D (fun i => row (P i) (b i) (y i) ((t i).send (P i) (b i) (d i) (a i))) := by
  apply v.records.eq
  intro i
  rw [row,row,Transition.trim (g i),ite_eq_left (q i)]
  have h := ((billable ..).mp (q i)).2
  generalize f : (d i).used (t i).prior.width=n at h ⊢
  clear f
  induction n with
  | zero =>
    simp only [rack,atSite,Transition.send,ite_eq_left (q i),Transition.skip,
      ite_eq_left (Nat.zero_le _)]
  | succ n ih =>
    rw [rack,rack,ih (by omega)]
    simp only [atSite,Transition.send,ite_eq_left (q i),Transition.skip,ite_eq_left h]

end Machine
end Two
