module
public import Two.Frontier.Exceptions

@[expose] public section
namespace Two.Transition
open Keys Duo Change Agenda

/-- Consider a residue that is neither old nor charged to a new local
key, and that misses the new raw sample at the frame under study. -/
structure Miss (P : Int) (b : Bool) (t : Transition) (i : Nat) (z : Int) : Prop where
  start : 1 ≤ i
  old : z ∉ (t.prior.site i).base.onSet
  raw : z ∉ (t.sites P b i).base.seen.fronts
  free : z ∉ t.extra P b i

variable {P z : Int} {b : Bool} {H h j i a n r : Nat} {d e : Agenda} {t : Transition}

theorem Miss.earlier (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (s : i ≤ r) (u : r ≤ t.keep) : z ∉ (t.prior.site r).base.onSet := by
  have c := m.start
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases g : i=r+1
    · rw [←g]; exact m.old
    exact fun f => ih (by omega) (by omega)
      (v.old.state.active _ (by omega : 1<r+1) (Nat.le_trans u v.next.stop) z f)

theorem Miss.prior (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (s : i < r) (u : r ≤ t.keep) : z ∉ t.prior.mids r := by
  have c := m.start
  exact fun f => m.earlier v (r:=r-1) (by omega) (by omega)
    (v.old.state.watch _ (by omega) (Nat.le_trans u v.next.stop) z f)

theorem Miss.excludes (m : Miss P b t i z)
    (s : i < r) (u : r ≤ t.keep+1) : z ∉ t.issues P b r :=
  fun x => m.free ((mem_union ..).mpr (.inl (mem_stockpile.mpr ⟨r,s,u,x⟩)))

theorem Miss.localKeys (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (s : i < r) (u : r ≤ t.keep+1) :
    z ∉ (t.after P b r).level.base ∧ z ∉ (t.after P b r).localMid P := by
  have c := m.start
  have k : z ∉ t.tips P b r := fun y => m.excludes s u ((mem_union ..).mpr (.inr y))
  unfold tips at k
  by_cases g : r ≤ t.keep
  · rw [ite_eq_left g] at k
    have d := m.prior v s g
    have f := (v.step (by omega) g).start.wall.data.2.1.2
    constructor
    · exact fun x => k ((mem_union ..).mpr (.inl ((mem_diff ..).mpr
        ⟨x,fun y => d ((mem_union ..).mpr (.inl y))⟩)))
    · exact fun x => k ((mem_union ..).mpr (.inr ((mem_diff ..).mpr
        ⟨x,fun y => d ((mem_union ..).mpr (.inr (f _ ((mem_union ..).mpr (.inr y)))))⟩)))
  · rw [ite_eq_right g,mem_union,not_or] at k
    exact k

/-- Project a fresh child tag through every intervening frame.
When its value changes the intervening base is charged. -/
theorem Miss.samples (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (s : i ≤ r) (u : r ≤ t.keep) : z ∉ ((t.after P b r).tags P).base.keys := by
  have c := m.start
  induction r with
  | zero => omega
  | succ r ih =>
    have g := (v.step (by omega) u).stop
    by_cases f : i=r+1
    · subst i
      exact fun h => m.raw (g.fits.signs.1.2 z h)
    have l : 1 < r+1 := by omega
    have j : r+1 ≤ e.len := by rw [v.next.len]; omega
    intro a
    rcases g.previous (v.left.includeEarlier _ l j) (v.right.includeEarlier _ l j)
      (v.right.link _ (by omega) j) a with x|x
    · exact ih (by omega) (by omega) x
    exact (m.localKeys v (by omega : i<r+1) (by omega)).1 x

theorem Miss.removed (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (s : i ≤ r) (u : r ≤ t.keep) : z ∉ (t.erasure P r).mid := by
  obtain ⟨_,_,_,_,_,_,x,y⟩ := v.events
  intro f
  rcases (mem_union ..).mp f with g|g
  · apply m.samples v s u
    rcases (mem_union ..).mp g with h|h
    · obtain ⟨k,a,c⟩ := (mem_image ..).mp h
      exact (mem_union ..).mpr (.inl ((mem_image ..).mpr ⟨_,(x.sound r u).active k a,c⟩))
    exact (mem_union ..).mpr (.inr ((y.sound r u).active _ h))
  exact m.excludes (r:=r+1) (by omega) (by omega) ((mem_union ..).mpr (.inl g))

theorem Miss.middle (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (s : i < r) (u : r ≤ t.keep+1) : z ∉ ((t.after P b r).link P).mid.keys := by
  have c := m.start
  have l : 1 < r := by omega
  have j : r ≤ e.len := by rw [v.next.len]; exact u
  intro f
  rcases (mem_union ..).mp f with g|g
  · apply m.samples v (by omega : i≤r-1) (by omega)
    rcases (mem_union ..).mp g with h|h
    · obtain ⟨k,a,c⟩ := (mem_image ..).mp h
      exact (mem_union ..).mpr (.inl ((mem_image ..).mpr ⟨_,v.left.inherited r l j k a,c⟩))
    exact (mem_union ..).mpr (.inr (v.right.inherited r l j _ h))
  exact (m.localKeys v s u).2 g

theorem Miss.neighbor (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (s : i < r) (u : r ≤ t.keep+1) : z ∉ t.mid P r := by
  have c := m.start
  intro p
  rw [←whereAt P b (by omega) u] at p
  rcases (mem_union ..).mp p with g|g
  · exact (m.localKeys v s u).1 g
  by_cases k : r ≤ t.keep
  · rw [stay P b (by omega) k] at g
    rcases (mem_union ..).mp g with h|h
    · exact m.prior v s k ((mem_union ..).mpr (.inr h))
    exact m.middle v s u h
  have x := m.middle v s u
  rw [show r=t.keep+1 by omega,build] at g
  rw [show r=t.keep+1 by omega] at x
  exact x g

theorem Miss.absent (m : Miss P b t i z) (v : t.Prepared P b H h j d e a n)
    (u : i ≤ t.keep) : z ∉ t.inc P b i := by
  intro p
  rcases (mem_union ..).mp p with g|g
  · obtain ⟨j,l,r,f⟩ := mem_stockpile.mp g
    change j ≤ t.keep at r
    rcases (mem_union ..).mp f with h|h
    · exact m.removed v (by omega : i≤j-1) (by omega) h
    exact m.neighbor v l (Nat.le.step r) ((mem_diff ..).mp h).1
  rcases (mem_union ..).mp g with h|h
  · exact m.removed v u (Nat.le_refl _) h
  rcases (mem_union ..).mp h with a|a
  · exact m.neighbor v (Nat.lt_succ_of_le u) (Nat.le_refl _) a
  exact m.free ((mem_union ..).mpr (.inr ((mem_diff ..).mpr ⟨a,m.old⟩)))

theorem Prepared.spill (v : t.Prepared P b H h j d e a n) (s : 1 ≤ i) (u : i ≤ t.keep) :
    (t.sites P b i).base.spill.size ≤ (t.prior.site i).base.spill.size+(t.extra P b i).size := by
  apply Nat.le_trans _ (card_union ..)
  apply card_mono
  intro z p
  obtain ⟨f,h⟩ := (mem_diff ..).mp p
  rw [trigger P b s u] at f
  by_cases k : z ∈ t.extra P b i
  · exact (mem_union ..).mpr (.inr k)
  have a : z ∈ (t.prior.site i).base.onSet := by
    by_cases o : z ∈ (t.prior.site i).base.onSet
    · exact o
    exfalso
    have m : Miss P b t i z := ⟨s,o,h,k⟩
    exact m.absent v u (((mem_union ..).mp (((mem_union ..).mp f).resolve_right h)).resolve_left o)
  have b := ((v.step s u).raised v.old.pos).seen.1.2.2
  exact (mem_union ..).mpr (.inl ((mem_diff ..).mpr ⟨a,fun g => h (b _ g)⟩))

end Two.Transition
