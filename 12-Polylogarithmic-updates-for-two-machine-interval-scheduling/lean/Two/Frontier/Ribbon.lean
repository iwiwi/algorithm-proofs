module
public import Two.Frontier.FirstLoss
public import Two.Frontier.Thin

@[expose] public section
namespace Two
open Keys Duo Agenda Change

/-- Per-site chronological data visible to the parent. The numbers are
accounting variables. Only the face records are used for evaluation. -/
structure Ribbon where
  face : Nat → Face
  width : Sizes
  alarm : Sizes
  quota : Sizes

structure Deck where
  site : Nat → Site
  width : Sizes
  alarm : Sizes
  quota : Sizes

def Face.copy (x : Face) := { x with edge := Window.null, sent := empty }
def radius (P : Int) (h : Nat) : Int := (2^h : Int)*P
theorem radius_next (P : Int) (h : Nat) : radius P (h+1) = radius P h+radius P h := by
  rw [radius,radius,Int.pow_succ,show (2:Int)=1+1 by decide,Int.mul_add,Int.mul_one,Int.add_mul]

def Deck.ribbon (P : Int) (b : Bool) (x : Deck) : Ribbon :=
  ⟨fun i => (x.site i).face P b,x.width,x.alarm,x.quota⟩

namespace Ribbon

def last (x : Ribbon) (d : Agenda) := x.face d.len
def atAge (x : Ribbon) (d : Agenda) (i : Nat) := d.after x.width i
def space (x : Ribbon) (d : Agenda) (i : Nat) := d.span x.width i

structure Valid (P : Int) (H h j : Nat) (d : Agenda) (x : Ribbon) : Prop where
  unit : x.face 0 = Face.unit
  ok : ∀ i, i ≤ d.len → (x.face i).Good P
  range : ∀ i, i ≤ d.len → (x.face i).value.Range (radius P h)
  link : ∀ i, 1 ≤ i → i ≤ d.len → (x.face i).Peer P (x.face (i-1))
  tier : ∀ i, 1 ≤ i → i ≤ d.len →
    Tier P H h j (x.atAge d i) (x.space d i) (x.alarm i) (decide (i=1)) (x.face i)
  cold : ∀ i, i ≤ d.len → x.atAge d i = 0 → (x.face i).signs.Tiny
  blank : ∀ i, 1 ≤ i → i ≤ d.len → x.space d i = 0 →
    x.face i = (x.face (i-1)).copy
  settled : ∀ i, i ≤ d.len → Settled P (x.face i).duo (x.face i).val
  includeEarlier : ∀ i, 1 < i → i ≤ d.len → ∀ z ∈ (x.face i).signs.fronts,
    z ∈ (x.face (i-1)).signs.fronts
  plain : ∀ i, 1 ≤ i → i ≤ d.len →
    (x.face i).book.Ordinary H h (x.width i+d.after x.width i) (d.after x.width i / H)
  inherited : ∀ i, 1 < i → i ≤ d.len → ∀ z ∈ (x.face i).book.mid,
    z ∈ (x.face (i-1)).signs.fronts
  smallMiddle : ∀ i, i ≤ d.len → (x.face i).signs.middle.size ≤ 1
  reserve : ∀ i, 1 < i → i ≤ d.len → (x.face i).book.base.size ≤ x.quota i ∧
    H*x.quota i ≤ x.width i+d.after x.width i
  thin : ∀ i, 1 ≤ i → i ≤ d.len →
    Thin P H h (x.space d i) (x.face i) (x.face (i-1))
  sent : ∀ i, 1 ≤ i → i ≤ d.len →
    (x.face i).sent.size ≤ 2*group H j (x.space d i)

variable {P : Int} {H h j i k a n m s : Nat} {d e : Agenda} {x y : Ribbon}
  {q : Nat → Notice}

theorem Valid.trigger (p : Large H) (g : h ≤ H) (v : x.Valid P H h j d)
    (r : 1 ≤ i) (l : i ≤ d.len) :
    (x.face i).book.all.size ≤ amp H 11 3 (d.span x.width i) :=
  Nat.le_trans (x.face i).book.all_le
    ((v.tier i r l).ordinary.amount p g (Nat.le_add_left ..))

theorem Valid.rest (v : x.Valid P H h j d)
    (r : 1 ≤ i) (l : i ≤ d.len) (t : x.atAge d i = 0) :
    x.alarm i = 0 := by
  have h := (v.tier _ r l).count
  rw [t,group_zero] at h
  exact Nat.eq_zero_of_le_zero h

theorem Valid.tiny (v : x.Valid P H h j d) :
    (x.last d).signs.Tiny := v.cold _ (Nat.le_refl _) (d.endTail x.width)

theorem Valid.small {H h j : Nat} (v : x.Valid P H h j d)
    (g : Large H) (u : h ≤ H) (s : 1 ≤ d.len) :
    let z := x.last d
    z.book.weight+z.sent.size ≤ amp H 12 0 (resource H j 0 (x.width d.len) (decide (d.len=1))) := by
  have w := v.tier d.len s (Nat.le_refl _)
  have a := w.ordinary.sharp g u
  have b := v.sent d.len s (Nat.le_refl _)
  simp only [atAge,space,span,endTail,Nat.mul_zero,Nat.add_zero] at a b
  have z := Resource.basic (f:=0) (j:=j) (n:=x.width d.len) (t:=decide (d.len=1)) g (Nat.zero_le _)
  rw [Nat.add_zero] at z
  have := g.minAmp 11 0 (group H j (x.width d.len))
  have := g.boost 11 0 (group H j (x.width d.len))
  simp only [resource,last,Nat.reduceAdd] at *
  omega

/-- Upward information about a change of one row. n is the current
number of leaf changes, bounded by one. -/
structure Alter (P : Int) (H h : Nat) (d : Agenda) (k a n : Nat)
    (x y : Ribbon) (q : Nat → Notice) : Prop where
  width : y.width = d.renew x.width k a
  sound : ∀ i, i ≤ k → Notice.Sound P ⟨x.face i,y.face i⟩ (q i)
  small : ∀ i, i ≤ k → (q i).Narrow H h n
  emit : ∀ i, 1 ≤ i → i ≤ k → x.alarm i+(q i).changed.size ≤ y.alarm i
  still : d.arrive x.width k a = 0 → ∀ i, i ≤ k →
    x.face i = y.face i ∧ x.alarm i = y.alarm i ∧ q i = Notice.quiet
  miss : ∀ i, 1 < i → i ≤ k →
    y.quota i+((x.face i).misses (q i)).size ≤ x.quota i+n

theorem Alter.packed (v : x.Alter P H h d k a n y q) (g : Next H d e k) :
    y.space e (k+1) = d.arrive x.width k a := by
  rw [space,v.width,(g.born ..).2]

end Ribbon

namespace Deck

def atRank (l r : Ribbon) (x : Deck) (i : Nat) : Station :=
  ⟨l.face i,r.face i,r.face (i-1),x.site (i-1),x.site i⟩

def bank (P : Int) (b : Bool) (d : Agenda) (l r : Ribbon) (x : Deck) (i : Nat) :=
  (x.atRank l r i).ledger P b (d.span x.width i) (l.alarm i) (r.alarm i)

def mids (x : Deck) (i : Nat) := (x.site i).edge.data.watched

def bills (P : Int) (l r : Ribbon) (x : Deck) (i : Nat) := (x.atRank l r i).bill P

def score (P : Int) (b : Bool) (H j : Nat) (d : Agenda) (l r : Ribbon) (x : Deck) :=
  d.score H j x.width (x.bank P b d l r)

/-- Real edits pay for cut lists. The weighted clock also advances
when a positive carry passes through without a local edit. -/
def exposure (d : Agenda) (x : Sizes) (H i : Nat) :=
  1000000*(amp H 4 1 (d.after x i)+amp H 4 0 (d.age x i))

theorem exposure_le {H : Nat} {d : Agenda} (v : d.Valid H) (x : Sizes) (i : Nat) :
    exposure d x H i ≤ amp H 5 1 (d.after x i) := by
  have z := amp_mono H 4 0 (v.hi x i)
  rw [←amp_scale,←amp_more] at z
  simp only [Nat.reduceAdd] at z
  rw [exposure,amp_succ _ 4]
  omega

theorem inflate {P : Int} {s : Station} {b : Bool} {R T E a c u : Nat}
    (v : s.Account P b R E a c u) (w : R ≤ T) : s.Account P b T E a c u := by
  obtain ⟨h,i,j,k,l,m,n,o,p,q,r,t⟩ := v
  exact ⟨h,i,by omega,k,by omega,by omega,by omega,o,p,q,r,by cases b <;> simp at t ⊢ <;> omega⟩

structure State (P : Int) (b : Bool) (H : Nat) (d : Agenda) (l r : Ribbon)
    (x : Deck) : Prop where
  unit : x.site 0 = Site.unit
  charge : ∀ i, 1 ≤ i → i ≤ d.len → l.width i+r.width i ≤ x.width i
  ready : ∀ i, 1 ≤ i → i ≤ d.len → (x.atRank l r i).Ready P b
  peer : ∀ i, 1 ≤ i → i ≤ d.len →
    ((x.site i).face P b).Peer P ((x.site (i-1)).face P b)
  active : ∀ i, 1 < i → i ≤ d.len → ∀ z ∈ (x.site i).base.onSet,
    z ∈ (x.site (i-1)).base.onSet
  watch : ∀ i, 1 < i → i ≤ d.len → ∀ z ∈ x.mids i,
    z ∈ (x.site (i-1)).base.onSet
  allowance : ∀ i, 1 ≤ i → i ≤ d.len →
    H*(x.site i).base.spill.size ≤ Relay.allowance d x.width (x.bills P l r) H i
  book : ∀ i, 1 ≤ i → i ≤ d.len →
    (x.atRank l r i).Account P b (exposure d x.width H i) (amp H 5 0 (d.after x.width i))
      (l.alarm i) (r.alarm i) (x.alarm i)
  cold : ∀ i, 1 ≤ i → i ≤ d.len → d.after x.width i = 0 →
    (x.site i).mature = false ∧ x.alarm i = 0 ∧
    (x.site i).base.seen = ((x.atRank l r i).tags P).keys.asMarks
  blank : ∀ i, 1 ≤ i → i ≤ d.len → d.span x.width i = 0 →
    x.site i = (x.site (i-1)).echo
  plain : ∀ i, 1 ≤ i → i ≤ d.len →
    Station.Plain P H (d.after x.width i / H) (x.atRank l r i)
  reserve : ∀ i, 1 < i → i ≤ d.len →
    l.quota i+r.quota i+((x.atRank l r i).outside P).size ≤ x.quota i ∧
    H*x.quota i ≤ x.width i+d.after x.width i
  stale : ∀ i, 1 ≤ i → i ≤ d.len →
    (Witness.waste P ((x.site i).base.light P b) ((x.site (i-1)).base.light P b)
      (x.site i).sent).size ≤ x.alarm i

end Deck
end Two
