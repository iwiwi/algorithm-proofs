module
public import Two.Frontier.Ledger

@[expose] public section
namespace Two
open Keys Duo Change

def Face.misses (s : Face) (q : Notice) := q.cuts.base.diff s.book.base

namespace Station

variable {P : Int} {b : Bool} {s t : Station} {q : Toll}

def outside (P : Int) (s : Station) := s.level.base.diff (s.link P).base.keys

theorem cover_outside (P : Int) (s : Station) :
    s.level.base.size ≤ s.left.book.base.size+s.right.book.base.size+(s.outside P).size := by
  have c : s.level.base.size ≤ ((s.link P).base.keys.union (s.outside P)).size := by
    apply card_mono
    intro z h
    by_cases m : z ∈ (s.link P).base.keys
    · exact (mem_union ..).mpr (.inl m)
    exact (mem_union ..).mpr (.inr ((mem_diff ..).mpr ⟨h,m⟩))
  exact Nat.le_trans c (Nat.le_trans (card_union ..) (Nat.add_le_add_right
    (Nat.le_trans (card_union ..) (Nat.add_le_add_right (transmit_size ..) _)) _))

theorem disjoint (l r : Keys) : (l.diff (l.diff r)).size+(l.diff r).size=l.size :=
  card_remainder (fun _ e => ((mem_diff ..).mp e).1)

/-- A lost projection can enter the local reserve only on a right
release which was outside the right store but inside the parent store. -/
theorem Step.lose (w : Step P b s t q) :
    let a := s.right.misses q.right
    (t.outside P).size ≤ (s.outside P).size + (a.diff (a.diff s.level.base)).size := by
  have j : t.level = s.level.feed (t.link P) := by
    obtain ⟨_,_,_,k⟩ := w.renew
    unfold level
    rw [k]
    rfl
  refine Nat.le_trans ?_ (card_union ..)
  apply card_mono
  intro x h
  rw [outside,j] at h
  obtain ⟨old,out⟩ := (mem_diff ..).mp h
  have v : x ∈ s.level.base := ((mem_union ..).mp old).resolve_right out
  have d : x ∉ s.right.book.base :=
    fun k => out ((mem_union ..).mpr (.inr (w.right.book.1.2.2 x k)))
  apply (mem_union ..).mpr
  by_cases y : x ∈ (s.link P).base.keys
  · right
    refine (mem_diff ..).mpr ⟨(mem_diff ..).mpr ⟨?_,d⟩,fun k => ((mem_diff ..).mp k).2 v⟩
    obtain ⟨t₀,g,rfl⟩ := (mem_image ..).mp (((mem_union ..).mp y).resolve_right d)
    have a : s.right.duo.f t₀ ≤ t.right.duo.f t₀ := w.right.first.cmp.lo _
    rcases Int.lt_or_eq_of_le a with e|e
    · exact w.right.first.cmp.shift t₀ e
    exact False.elim (out ((mem_union ..).mpr (.inl
      ((mem_image ..).mpr ⟨t₀,w.left.book.1.2.2 _ g,congrArg (·%P) e.symm⟩))))
  exact .inl ((mem_diff ..).mpr ⟨v,y⟩)

/-- A parent miss is outside the old parent store. It cannot be one
of the right releases used to pay for a lost projection. -/
theorem Step.misses (w : Step P b s t q) :
    ((s.site.face P b).misses (events P b s t q)).size ≤ (s.left.misses q.left).size+
      ((s.right.misses q.right).diff s.level.base).size := by
  refine Nat.le_trans ?_ (Nat.le_trans
    (card_union (transmit P s.right.duo.f (s.left.misses q.left)) _)
    (Nat.add_le_add_right (transmit_size ..) _))
  apply card_mono
  intro z m
  obtain ⟨a,d⟩ := (mem_diff ..).mp m
  have f : z ∉ (s.link P).base.keys := fun e => d (w.start.wall.data.1.2 z e)
  apply (mem_union ..).mpr
  rcases (mem_union ..).mp a with y|y
  · left
    obtain ⟨t₀,v,rfl⟩ := (mem_image ..).mp y
    exact (mem_image ..).mpr ⟨t₀,(mem_diff ..).mpr
      ⟨v,fun q => f ((mem_union ..).mpr (.inl ((mem_image ..).mpr ⟨t₀,q,rfl⟩)))⟩,rfl⟩
  exact .inr ((mem_diff ..).mpr ⟨(mem_diff ..).mpr
    ⟨y,fun q => f ((mem_union ..).mpr (.inr q))⟩,d⟩)

theorem Step.loss (w : Step P b s t q) :
    (t.outside P).size + ((s.site.face P b).misses (events P b s t q)).size ≤
    (s.outside P).size+(s.left.misses q.left).size+(s.right.misses q.right).size := by
  have := disjoint (s.right.misses q.right) s.level.base
  have := w.lose
  have := w.misses
  omega

end Station
end Two
