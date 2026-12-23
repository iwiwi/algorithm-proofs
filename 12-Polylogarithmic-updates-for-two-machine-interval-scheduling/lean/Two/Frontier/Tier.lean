module
public import Two.Frontier.SiteScale

@[expose] public section
namespace Two
open Keys Duo

/-- All time ranks are paid for by the unweighted span. -/
def resource (H j _f n : Nat) (_initial : Bool) := group H j n

namespace Resource

variable {H j f n i l k r : Nat} {t b : Bool}

theorem age (p : Large H) (h : f ≤ n) :
    group H j f ≤ resource H (layer j b) f n t := by
  exact Nat.le_trans (p.groupStep b j f) (group_grow _ _ h)

theorem basic (p : Large H) (h : f ≤ n) : amp H 10 2 (n+f) ≤ resource H j f n t := by
  rw [amp_add]
  have := p.boost 10 2 n
  have := amp_mono H 10 2 h
  have := p.holds j n (i:=11) (d:=2) (by decide) (by decide)
  simp only [Nat.reduceAdd] at *
  exact Nat.le_trans (by omega) (show amp H 11 2 n ≤ group H j n from p.holds _ _ (by decide) (by decide))

theorem double (p : Large H) : amp H 10 2 (n+n) ≤ resource H j f n t := by
  rw [amp_add]
  have := p.boost 10 2 n
  have := p.holds j n (i:=11) (d:=2) (by decide) (by decide)
  simp only [Nat.reduceAdd] at *
  exact Nat.le_trans (by omega) (show amp H 11 2 n ≤ group H j n from p.holds _ _ (by decide) (by decide))

theorem width (p : Large H) : n ≤ resource H j f n t := by
  exact p.groupMin _ _

theorem combine (p : Large H) (_d : i+k ≤ f) (e : l+r ≤ n) :
    resource H j i l t+resource H j k r t ≤ resource H (layer j b) f n t := by
  exact Nat.le_trans (group_sum H j e) (p.groupStep b j n)

end Resource

/-- The grades of a spatial view. n is live volume, f is the weighted
volume of all strictly younger time frames, including partial carries. -/
structure Tier (P : Int) (H h j f n u : Nat) (t : Bool) (x : Face) : Prop where
  ordinary : x.book.Ordinary H h n f
  marks : x.signs.Modest H h (group H j f)
  other : x.kw.size ≤ amp H 10 0 (resource H j f n t)
  count : u ≤ group H j f
  light : x.signs.Light H h f
  linear : u ≤ h*amp H 22 1 f
  labels : x.limit P H h f

namespace Station

variable {P : Int} {b t : Bool} {s : Station} {H h j f n i k l r a c u : Nat}

structure Params (P : Int) (b : Bool) (H h j f n : Nat) (t : Bool) (s : Station)
    (i l a k r c u : Nat) : Prop where
  pos : 0<P
  low : s.left.Good P
  high : s.right.Good P
  data : s.level.weight ≤ amp H 10 2 (n+n)
  fee : (s.link P).mass ≤ amp H 10 2 (n+n)
  large : Large H
  len : h+1 ≤ H
  book : l+r ≤ n
  age : i+k ≤ f
  less : f ≤ n
  prior : s.older.shadow.size ≤ amp H 8 0 (resource H (layer j b) f n t)+21
  extra : s.site.base.spill.size ≤ amp H 16 0 f+1
  start : f = 0 → u = 0
  young : s.site.mature → 1 ≤ f
  zero : n = 0 → s.other.size = 0
  pair : s.left.sent.size+s.right.sent.size ≤ 2*group H j n
  ready : s.Ready P b
  left : Tier P H h j i l a t s.left
  right : Tier P H h j k r c t s.right
  small : s.left.signs.middle.size ≤ 1 ∧ s.right.signs.middle.size ≤ 1
  funds : Account P b s (amp H 5 1 f) (amp H 5 0 f) a c u

structure Done (P : Int) (b : Bool) (H h j f n u : Nat) (t : Bool) (s : Station) : Prop where
  next : Tier P H h j f n u t (s.site.face P b)
  shadow : Free H j f s.site
  cost : s.reserve P b ≤ amp H 12 0 (resource H j f n t) + 1000

theorem Account.shadowBound (p : Large H) (len : h ≤ H)
    (left : s.left.signs.Light H h i) (right : s.right.signs.Light H h k)
    (e : i+k ≤ f) (small : s.left.signs.middle.size ≤ 1 ∧ s.right.signs.middle.size ≤ 1)
    (q : c ≤ group H j f) (high : s.raw.high.size ≤ amp H 21 2 f+14)
    (m : Account P b s (amp H 5 1 f) (amp H 5 0 f) a c u) :
    s.raw.total ≤ amp H 6 0 (group H j f)+20 := by
  have h₁ := placards_limits P s.left.duo s.right.duo s.right.val s.left.signs s.right.signs
  have a₀ : (s.tags P).base.mass ≤ s.left.signs.fronts.size+s.right.signs.fronts.size := h₁.1
  have a₁ : (s.tags P).endpts.mass ≤ s.left.signs.middle.size+s.right.signs.middle.size+
      s.left.signs.fronts.size+s.right.signs.fronts.size := h₁.2.2
  have := Nat.le_trans (amp_dist H _ 17 0 e) (amp_hm len _ _ _)
  have := p.holds j f (i:=18) (d:=1) (by decide) (by decide)
  have := p.holds j f (i:=5) (d:=0) (by decide) (by decide)
  have := p.holds j f (i:=5) (d:=1) (by decide) (by decide)
  have := p.holds j f (i:=21) (d:=2) (by decide) (by decide)
  have := p.minAmp 5 0 (group H j f)
  have := p.boost 5 0 (group H j f)
  have := m.low
  have := m.mid
  have := left.front
  have := right.front
  simp only [Marks.total,Nat.reduceAdd] at *
  omega

theorem signsCost (p : Large H) (len : h ≤ H) (e : i+k ≤ f)
    (l : s.left.signs.Light H h i) (r : s.right.signs.Light H h k)
    (small : s.left.signs.middle.size ≤ 1 ∧ s.right.signs.middle.size ≤ 1)
    (P : Int) (j : Nat) :
    (s.tags P).mass ≤ amp H 5 0 (group H j f)+20 := by
  have z := placards_limits P s.left.duo s.right.duo s.right.val s.left.signs s.right.signs
  have := Nat.le_trans (amp_dist H h 17 0 e) (amp_hm len _ _ _)
  have := Nat.le_trans (amp_dist H h 19 1 e) (amp_hm len _ _ _)
  have := p.holds j f (i:=18) (d:=1) (by decide) (by decide)
  have := p.holds j f (i:=20) (d:=2) (by decide) (by decide)
  have := p.minAmp 4 0 (group H j f)
  have := p.boost 4 0 (group H j f)
  cases l
  cases r
  simp only [tags,Face.plan,Shipment.mass,Nat.reduceAdd] at *
  omega

theorem visibleSize (p : Large H) (m : s.Account P b R E a c u)
    (v : s.raw.total ≤ amp H 6 0 n+20) (w : s.marks.fronts.size ≤ n+1) :
    s.marks.total ≤ amp H 7 0 n+25 := by
  have := m.down
  have := m.inner
  have := p.minAmp 6 0 n
  have := p.boost 6 0 n
  simp only [Marks.total,Nat.reduceAdd] at *
  omega

theorem Params.done (m : Params P b H h j f n t s i l a k r c u) :
    Done P b H (h+1) (layer j b) f n u t s := by
  have p := m.large
  have h₀ : h ≤ H := Nat.le_trans (Nat.le_succ _) m.len
  have o := (m.funds.plain p).ordinary p h₀ m.left.ordinary m.right.ordinary m.book m.age
  have a₀ : amp H 5 1 f ≤ group H j f := p.holds _ _ (by decide) (by decide)
  obtain ⟨light,active,high⟩ := m.funds.primary p m.len m.left.light m.right.light
    m.age m.young m.ready m.extra
  have a₁ : s.active.size ≤ group H j f+1 :=
    Nat.le_trans active (Nat.add_le_add_right (p.holds _ _ (by decide) (by decide)) _)
  have c₀ : a+c ≤ group H j f := Nat.le_trans (Nat.add_le_add
    m.left.count m.right.count) (group_sum H j m.age)
  have c₁ := Nat.le_trans (Nat.le_add_left ..) c₀
  have v := upper P h₀ m.left.marks m.right.marks (group_sum H j m.age)
  have y := m.funds.shadowBound p h₀ m.left.light m.right.light m.age m.small c₁ high
  have front : s.marks.fronts.size ≤ group H j f + 1 :=
    Nat.le_trans light.front (Nat.add_le_add_right (Nat.le_trans (amp_hm m.len 17 0 _)
      (p.holds _ _ (by decide) (by decide))) _)
  have g := m.funds.signs p v m.ready a₀ c₁ front
    (fun e => Nat.le_trans (m.young e) (p.groupMin ..))
  obtain ⟨labels,fund⟩ := m.funds.labels m.pos p m.len m.left.labels m.right.labels
    m.age m.low m.high m.young m.ready m.extra
  have line := m.funds.linear p fund active m.start
    (Nat.le_trans (Nat.add_le_add m.left.linear m.right.linear) (amp_dist H h 22 1 m.age))
  have q : u ≤ group H (layer j b) f := Nat.le_trans line (amp_hm m.len _ _ _)
  have p₀ := p.groupStep b j f
  have p₁ := Resource.age (j:=j) (t:=t) (b:=b) p m.less
  have E : Elastic H (resource H (layer j b) f n t) s :=
    ⟨Nat.le_trans m.data (Resource.double p),m.prior,m.pair⟩
  have w := m.funds.otherBound E p (Nat.le_trans a₀ p₁) (Nat.le_trans c₁ p₁)
    (fun e => m.zero (Nat.eq_zero_of_le_zero (Nat.le_trans (Resource.width p) (Nat.le_of_eq e))))
  have z := g.raise p₀
  refine ⟨⟨o,z,w,q,light,line,labels⟩,(free p y a₁).raise p b,?_⟩
  apply PriceLimit.rate _ p
  exact ⟨E.small,Nat.le_trans w (p.raise (by decide) (by decide) _),
    card_mono m.ready.own.subset, Nat.le_trans a₁ (Nat.add_le_add_right p₁ _),
    Nat.le_trans y (Nat.add_le_add_right (amp_mono _ _ _ p₁) _),
    Nat.le_trans (visibleSize p m.funds y front) (Nat.add_le_add_right (amp_mono _ _ _ p₁) _),
    Nat.le_trans m.fee (Resource.double p),
    Nat.le_trans (signsCost p h₀ m.age m.left.light m.right.light m.small P j)
      (Nat.add_le_add_right (amp_mono _ _ _ p₁) _),E.road p P⟩

end Station
end Two
