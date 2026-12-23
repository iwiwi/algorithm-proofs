module
public import Two.Frontier.TillSize

@[expose] public section
namespace Two.Station
open Keys Duo Change Lamp

/-- A cumulative bound local to a site and one time rank. The parameters
a and c count releases already emitted by the two children, and u counts
the releases emitted here. The credits R and E pay
changes since birth. The first two families use the smaller credit E. -/
structure Account (P : Int) (b : Bool) (s : Station) (R E a c u : Nat) : Prop where
  base : s.level.base.size ≤ (s.link P).base.mass+E
  middle : s.level.mid.size ≤ (s.link P).mid.mass+E
  extra : s.level.endpts.size ≤ (s.link P).endpts.mass+R
  low : s.raw.fronts.size ≤ (s.tags P).base.mass+E
  high : s.raw.high.size ≤ (s.tags P).mid.mass+R
  mid : s.raw.middle.size ≤ (s.tags P).endpts.mass+R+1000*c
  other : s.other.size ≤ (s.road P).mass+1+R+5*c
  lift : s.marks.fronts.size ≤ (s.raw.fronts.union s.active).size+1
  down : s.marks.high.size ≤ s.raw.high.size+1
  inner : s.marks.middle.size ≤ s.raw.middle.size+1
  orphan : (s.raw.fronts.diff (s.tags P).base.keys).size ≤ E
  sum : u ≤ if b then
      a+c+31*(s.anchor P+s.active.size)+s.site.base.fund P+R else a+c

variable {P : Int} {b : Bool} {s t : Station} {q : Toll} {R S a c u v w : Nat}

theorem Account.cold (h : Ready P b s) (e : s.site.mature = false)
    (i : s.level = (s.link P).keys) (m : s.raw = (s.tags P).keys.asMarks)
    (r : s.right.Good P) (k : s.other.size ≤ (s.road P).mass+1) (hp : 0 < P) :
    Account P b s 0 0 0 0 0 := by
  have a := (h.own.cold e).2.2
  have linkBound : (s.link P).Safe P := by
    exact ship_safe hp _ _ _ _ r.inside.1
  have tagBound : (s.tags P).Safe P := placards_safe hp _ _ _ _ r.mask
  constructor
  · simp only [i,Shipment.keys,Nat.add_zero]; exact linkBound.1.2
  · simp only [i,Shipment.keys,Nat.add_zero]; exact linkBound.2.1.2
  · simp only [i,Shipment.keys,Nat.add_zero]; exact linkBound.2.2.2
  · simp only [m,Shipment.keys,Book.asMarks,Nat.add_zero]; exact tagBound.1.2
  · simp only [m,Shipment.keys,Book.asMarks,Nat.add_zero]; exact tagBound.2.1.2
  · simp only [m,Shipment.keys,Book.asMarks,Nat.add_zero,Nat.mul_zero]; exact tagBound.2.2.2
  · exact k
  · exact Nat.le_trans a.1 (Nat.le_add_left ..)
  · exact Nat.le_trans a.2.1 (Nat.le_add_left ..)
  · exact Nat.le_trans a.2.2 (Nat.le_add_left ..)
  · have j : s.raw.fronts.diff (s.tags P).base.keys = Keys.empty := by
      rw [m]
      ext; simp [Book.asMarks,Shipment.keys]
    rw [j]; exact Nat.le_refl _
  · exact Nat.zero_le _

theorem Account.empty (h : Ready P b s) (e : s.site.mature = false)
    (i : s.level = Book.blank) (k : s.other = empty)
    (m : s.raw = (s.tags P).keys.asMarks) (r : s.right.Good P) (hp : 0 < P) :
    Account P b s 0 0 0 0 0 := by
  have a := (h.own.cold e).2.2
  have tagBound : (s.tags P).Safe P := placards_safe hp _ _ _ _ r.mask
  constructor
  · rw [i]; exact Nat.zero_le _
  · rw [i]; exact Nat.zero_le _
  · rw [i]; exact Nat.zero_le _
  · simp only [m,Shipment.keys,Book.asMarks,Nat.add_zero]; exact tagBound.1.2
  · simp only [m,Shipment.keys,Book.asMarks,Nat.add_zero]; exact tagBound.2.1.2
  · simp only [m,Shipment.keys,Book.asMarks,Nat.add_zero,Nat.mul_zero]; exact tagBound.2.2.2
  · rw [k]; exact Nat.zero_le _
  · exact Nat.le_trans a.1 (Nat.le_add_left ..)
  · exact Nat.le_trans a.2.1 (Nat.le_add_left ..)
  · exact Nat.le_trans a.2.2 (Nat.le_add_left ..)
  · have j : s.raw.fronts.diff (s.tags P).base.keys = Keys.empty := by
      rw [m]
      ext; simp [Book.asMarks,Shipment.keys]
    rw [j]; exact Nat.le_refl _
  · exact Nat.zero_le _

def Toll.firstPrice (q : Toll) :=
  1000 * (q.left.cuts.base.size+q.right.cuts.base.size+q.prior.cuts.base.size)

theorem Step.bookLimit (hp : 0 < P) (h : Step P b s t q) :
    t.level.base.size+(s.link P).base.mass ≤ s.level.base.size+(t.link P).base.mass+Toll.firstPrice q ∧
    t.level.mid.size+(s.link P).mid.mass ≤ s.level.mid.size+(t.link P).mid.mass+Toll.firstPrice q ∧
    t.level.endpts.size+(s.link P).endpts.mass ≤
      s.level.endpts.size+(t.link P).endpts.mass+1000*q.books := by
  have a : t.level = s.level.feed (t.link P) := by
    obtain ⟨_,_,_,e⟩ := h.renew
    unfold level; rw [e]; rfl
  rw [a]
  have k := h.right.first.free
  have i := h.prior.first.free
  have o := ((h.right.first.flip hp).before hp (h.left.first.round hp)).before hp i
  have x := h.start.wall.data
  refine ⟨x.1.grow (((k.sent hp h.left.book.1).mix (Parcel.kept h.right.book.1)).up ?_),
    x.2.1.grow ((((i.sent hp h.left.book.2.1).mix
      (Parcel.kept h.right.book.2.1)).mix (o.sent hp h.right.book.1)).up ?_),
    ((h.linked hp).growth x).2.2⟩
  all_goals unfold Toll.firstPrice; omega

theorem Step.rawLimit (hp : 0 < P) (h : Step P b s t q) :
    let n := levy q.left.cuts q.right.cuts q.right.changed.size
    t.raw.fronts.size+(s.tags P).base.mass ≤ s.raw.fronts.size+(t.tags P).base.mass+Toll.firstPrice q ∧
    t.raw.high.size+(s.tags P).mid.mass ≤ s.raw.high.size+(t.tags P).mid.mass+1000*q.books ∧
    t.raw.middle.size+(s.tags P).endpts.mass ≤ s.raw.middle.size+(t.tags P).endpts.mass+n := by
  have a : t.raw = s.raw.more (t.tags P) := by
    obtain ⟨_,_,_,e⟩ := h.renew
    unfold raw; rw [e]; rfl
  rw [a]
  have v : Still P (same id) 0 := .fixed (Circle.id _)
  have w := shift_motion hp h.left.first h.right.first v h.left.signs h.right.signs
  have r : levy q.left.cuts q.right.cuts 0 ≤ 1000*q.books := by unfold Toll.books levy; omega
  have k := h.right.first.free
  refine ⟨h.start.fits.signs.1.grow (((k.sent hp h.left.signs.1).mix (Parcel.kept h.right.signs.1)).up ?_),
    h.start.fits.signs.2.1.grow (w.2.1.up r),((h.sent hp).growth h.start.fits.signs).2.2⟩
  unfold Toll.firstPrice; omega

theorem Step.kwLimit (hp : 0 < P) (h : Step P b s t q) :
    t.other.size+(s.road P).mass ≤ s.other.size+(t.road P).mass+
      (5*q.right.changed.size+1) := by
  have a : t.other = s.other.union (t.road P).keys := by
    obtain ⟨_,_,_,e⟩ := h.renew
    unfold other Station.road
    rw [e]
    rfl
  rw [a]
  exact h.start.wall.fence.grow (h.road hp)

end Two.Station
