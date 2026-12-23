module
public import Two.Frontier.LocalCost

@[expose] public section
namespace Two
open Keys Duo Change Lamp

theorem Keys.retained {s t x : Keys} (h : ∀ z ∈ s, z ∈ t) (a : x.size ≤ s.size+1)
    (b : ∀ z ∈ s, z ∈ x) : (x.union t).size ≤ t.size+1 := by
  have e : (x.diff s).size ≤ 1 := by
    have c := card_split x s
    have d : s.diff x = empty := by ext; simp; exact b _
    have u : empty.size = 0 := rfl
    rw [d] at c; omega
  have u : (x.union t).size ≤ (t.union (x.diff s)).size := by
    apply card_mono
    intro z
    simp; grind
  exact Nat.le_trans u (Nat.le_trans (card_union ..) (Nat.add_le_add_left e _))

theorem Keys.retainedOrTiny {s t x : Keys} (h : ∀ z ∈ s, z ∈ t)
    (a : x.size ≤ s.size+1) (b : (∀ z ∈ s, z ∈ x) ∨ x.size ≤ 1) :
    (x.union t).size ≤ t.size+1 := by
  rcases b with k|k
  · exact retained h a k
  · exact Nat.le_trans (card_union ..) (by omega)

namespace Station
variable {P : Int} {b : Bool} {s t : Station} {q : Toll} {R E F S a c u v w : Nat}

theorem Account.exposed (hp : 0 < P) (z : Step P b s t q) (h : Account P b s R E a c u) :
    t.marks.fronts.size ≤ (t.raw.fronts.union t.active).size+1 ∧
    t.marks.high.size ≤ t.raw.high.size+1 ∧ t.marks.middle.size ≤ t.raw.middle.size+1 := by
  have e : t.marks = s.marks.mix (Site.reveal b t.site.base) := by
    obtain ⟨_,_,_,k⟩ := z.renew
    unfold marks
    rw [k]; rfl
  have n := z.raised hp
  have q := n.seen.1.union n.onSet
  have x : (s.marks.fronts.union (t.raw.fronts.union t.active)).size ≤
      (t.raw.fronts.union t.active).size+1 := by
    apply retainedOrTiny q.2.2 h.lift
    cases r : s.site.mature with
    | true => exact .inl (z.start.own.hot r).2.1
    | false => exact .inr (z.start.own.cold r).2.2.1
  rw [e]
  refine ⟨x,
    retainedOrTiny n.seen.2.1.2.2 h.down ?_,?_⟩
  · cases r : s.site.mature with
    | true => exact .inl (z.start.own.hot r).2.2.1
    | false => exact .inr (z.start.own.cold r).2.2.2.1
  · cases b with
    | true =>
      rw [←e]; exact Nat.le_trans (z.stop.own.smallMiddle rfl) (Nat.le_add_left ..)
    | false =>
      refine retainedOrTiny n.seen.2.2.2.2 h.inner ?_
      cases r : s.site.mature with
      | true => exact .inl (z.start.own.hot r).2.2.2
      | false => exact .inr (z.start.own.cold r).2.2.2.2

end Station
end Two

namespace Two.Station
open Keys Duo Change Lamp

variable {P : Int} {b : Bool} {s t : Station} {q : Toll} {R E F S a c u v w : Nat}

theorem Step.orphan (z : Step P b s t q) :
    (t.raw.fronts.diff (t.tags P).base.keys).size ≤
      (s.raw.fronts.diff (s.tags P).base.keys).size+Toll.firstPrice q := by
  have j : t.raw = s.raw.more (t.tags P) := by
    obtain ⟨_,_,_,k⟩ := z.renew
    unfold raw; rw [k]; rfl
  refine Nat.le_trans ?_ (Nat.le_trans
    (card_union (s.raw.fronts.diff (s.tags P).base.keys) q.right.cuts.base)
    (Nat.add_le_add_left (by unfold Toll.firstPrice; omega) _))
  apply card_mono
  intro x a
  rw [j] at a
  obtain ⟨old,out⟩ := (mem_diff ..).mp a
  have h : x ∈ s.raw.fronts := ((mem_union ..).mp old).resolve_right out
  apply (mem_union ..).mpr
  by_cases u : x ∈ (s.tags P).base.keys
  · right
    rcases (mem_union ..).mp u with y|y
    · obtain ⟨w,m,rfl⟩ := (mem_image ..).mp y
      have c : s.right.duo.f w ≤ t.right.duo.f w := z.right.first.cmp.lo w
      rcases Int.lt_or_eq_of_le c with e|e
      · exact z.right.first.cmp.shift w e
      exact False.elim (out ((mem_union ..).mpr (.inl
        ((mem_image ..).mpr ⟨w,z.left.signs.1.2.2 _ m,congrArg (·%P) e.symm⟩))))
    exact False.elim (out ((mem_union ..).mpr (.inr (z.right.signs.1.2.2 _ y))))
  exact .inl ((mem_diff ..).mpr ⟨h,u⟩)

theorem Account.more (hp : 0 < P) (z : Step P b s t q)
    (h : Account P b s R E a c u)
    (e : R+100000*(q.books+1) ≤ S) (cheap : E+Toll.firstPrice q ≤ F)
    (la : a+q.left.changed.size ≤ v) (rc : c+q.right.changed.size ≤ w) :
    Account P b t S F v w (u+(events P b s t q).changed.size) := by
  have l := z.bookLimit hp
  have d := z.rawLimit hp
  have k := z.kwLimit hp
  have m := h.exposed hp z
  have r := h.sum
  have lost := Nat.le_trans z.orphan (Nat.le_trans (Nat.add_le_add_right h.orphan _) cheap)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := h
  have lim : levy q.left.cuts q.right.cuts q.right.changed.size ≤
      1000*(q.books+q.right.changed.size) := by unfold levy Toll.books; omega
  constructor
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact m.1
  · exact m.2.1
  · exact m.2.2
  · exact lost
  · have a₀ := z.rupture hp
    have a₁ := old_bound P s t q
    unfold Toll.moved at a₁
    cases b with
    | false =>
      change u+(oldLevels P s t q).size ≤ v+w
      change u ≤ a+c at r
      omega
    | true =>
      change u ≤ a+c+31*(s.anchor P+s.active.size)+s.site.base.fund P+R at r
      have t₀ := (z.raised hp).strictRate hp z.fills z.beforeThin z.afterThin
      have t₂ := ((z.raised hp).pay hp).2
      have t₃ : (broken P s t q).base.size ≤ (broken P s t q).weight := by
        unfold Book.weight; omega
      simp only [events,anchor,active,ite_true]
      simp only [anchor,active] at r
      omega

theorem Step.budget (hp : 0 < P) (z : Step P b s t q) :
    (total P b s t q+s.reserve P b = t.reserve P b+100000*q.coin) ∧
    (events P b s t q).changed.size + (broken P s t q).weight + s.news t + 1 ≤
      total P b s t q :=
  ⟨(z.summary hp).2,z.volume hp⟩

end Two.Station
