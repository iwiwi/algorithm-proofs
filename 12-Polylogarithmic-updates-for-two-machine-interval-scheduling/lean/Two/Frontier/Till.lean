module
public import Two.Frontier.Station

@[expose] public section
namespace Two.Station
open Keys Duo Lamp Change

def chargeLink (P : Int) (s t : Station) (q : Toll) :=
  Shipment.cash ⟨s.link P,t.link P⟩ (1000*q.books)
def chargeSigns (P : Int) (s t : Station) (q : Toll) :=
  Shipment.cash ⟨s.tags P,t.tags P⟩ (levy q.left.cuts q.right.cuts q.right.changed.size)
def chargeRoad (P : Int) (s t : Station) (q : Toll) :=
  (s.road P).cash (t.road P) (5*q.right.changed.size+1)
def chargeWindow (P : Int) (b : Bool) (s t : Station) (q : Toll) :=
  Window.price P (windows s t) (flow P b s t) (broken P s t q) (events P b s t q).changed
def chargeAct (P : Int) (s t : Station) (q : Toll) :=
  amount P s.site.base t.site.base (broken P s t q)
def actKeys (P : Int) (s t : Station) (q : Toll) :=
  sides P s.site.base t.site.base (broken P s t q)
def chargeChange (P : Int) (s t : Station) (q : Toll) :=
  Lamp.cost P s.site.base t.site.base (broken P s t q) (oldLevels P s t q)
def planCost (P : Int) (b : Bool) (s t : Station) (q : Toll) :=
  chargeLink P s t q + chargeSigns P s t q + chargeRoad P s t q +
  chargeWindow P b s t q + chargeAct P s t q + (actKeys P s t q).size +
  chargeChange P s t q + q.coin + (broken P s t q).weight +
  (oldLevels P s t q).size + (events P b s t q).changed.size

variable {P : Int} {b : Bool} {s t : Station} {q : Toll}

structure Quote (P : Int) (b : Bool) (s t : Station) (q : Toll) : Prop where
  link : chargeLink P s t q+(s.link P).mass ≤ (t.link P).mass+3000*q.coin
  tags : chargeSigns P s t q+(s.tags P).mass ≤ (t.tags P).mass+3000*q.coin
  road : chargeRoad P s t q+(s.road P).mass ≤ (t.road P).mass+5*q.coin
  delta : (broken P s t q).weight ≤ 24*q.coin
  old : (oldLevels P s t q).size ≤ q.coin
  win : chargeWindow P b s t q+s.samples P b ≤
    t.samples P b+1560*q.coin+5*(events P b s t q).changed.size
  active : chargeAct P s t q+s.anchor P ≤ t.anchor P+120*q.coin
  monotone : s.active.size ≤ t.active.size
  sides : (actKeys P s t q).size+s.anchor P+s.active.size ≤
    t.anchor P+t.active.size+120*q.coin
  change : chargeChange P s t q+s.crossing P =
    t.crossing P+20*((oldLevels P s t q).size+(actKeys P s t q).size)
  limit : (events P b s t q).changed.size ≤ chargeChange P s t q + q.coin

theorem Step.quote (hp : 0 < P) (z : Step P b s t q) : Quote P b s t q := by
  have d : q.books ≤ q.coin := Nat.le_trans (Nat.le_add_right ..) (Nat.le_succ _)
  have h := z.raised hp
  have u := z.rupture hp
  have e := h.pay hp
  have f := h.cost hp
  have v := old_bound P s t q
  constructor
  · exact Nat.le_trans (Nat.le_of_eq (z.linked hp).cash) (by dsimp; omega)
  · apply Nat.le_trans (Nat.le_of_eq (z.sent hp).cash)
    simp only [levy,Toll.coin,Toll.books,Toll.moved]
    omega
  · apply Nat.le_trans (Nat.le_of_eq (Nat.add_comm ..))
    apply Nat.le_trans (Nat.le_of_eq (z.road hp).increase)
    unfold Toll.coin Toll.moved; omega
  · omega
  · unfold Toll.coin; omega
  · have k := ((z.window hp).rates hp).1
    change chargeWindow P b s t q+s.samples P b =
      t.samples P b+65*(broken P s t q).weight+5*(events P b s t q).changed.size at k
    omega
  · have i := e.1
    unfold chargeAct anchor
    unfold Book.weight at u
    omega
  · exact card_mono h.carried
  · unfold actKeys anchor Station.active
    omega
  · exact f.1
  · have w : (Lamp.changes P s.site.base t.site.base (broken P s t q) (oldLevels P s t q)).size ≤
        chargeChange P s t q := f.2
    have l : (s.site.base.cut P).size ≤ 1 := pulse_le ..
    have := card_union (s.site.base.cut P)
      (Lamp.changes P s.site.base t.site.base (broken P s t q) (oldLevels P s t q))
    apply Nat.le_trans (alarms_le P b s.site.base t.site.base (broken P s t q) (oldLevels P s t q))
    simp only [unhook,Toll.coin]
    split <;> omega

theorem Quote.rate (h : Quote P b s t q) :
    planCost P b s t q+s.pen P b ≤ t.pen P b+100000*q.coin := by
  cases h
  unfold planCost pen
  omega

end Two.Station
