module
public import Two.Frontier.Prepared

@[expose] public section
namespace Two
open Keys Duo Change Agenda

/-- Compare two adjacent time frames. A projected front either survives
at its older location or occurs in the book between the frames. -/
theorem Station.Ready.previous {P z : Int} {b : Bool} {s : Station} {a : Face}
    (v : s.Ready P b) (l : ∀ k ∈ s.left.signs.fronts, k ∈ a.signs.fronts)
    (r : ∀ k ∈ s.right.signs.fronts, k ∈ s.prior.signs.fronts)
    (peer : s.right.Peer P s.prior) (t : z ∈ (s.tags P).base.keys) :
    z ∈ (a.plan P s.prior).base.keys ∨ z ∈ s.level.base := by
  rcases (mem_union ..).mp t with y|y
  · obtain ⟨k,m,h⟩ := (mem_image ..).mp y
    change s.right.duo.f k%P = z at h
    by_cases e : s.right.duo.f k = s.prior.duo.f k
    · left
      exact (mem_union ..).mpr (.inl ((mem_image ..).mpr ⟨_,l _ m,by rw [e] at h; exact h⟩))
    right
    have p : s.right.duo.f k%P ∈ s.right.book.base := peer.ordinary.fast.whereAt _ e
    rw [←h]
    exact v.wall.data.1.2 _ ((mem_union ..).mpr (.inr p))
  exact .inl ((mem_union ..).mpr (.inr (r _ y)))

theorem Station.Ready.earlier {P z : Int} {b : Bool} {s : Station} {a : Face}
    (v : s.Ready P b) (w : Site.Fits P a s.prior s.older)
    (l : ∀ k ∈ s.left.signs.fronts, k ∈ a.signs.fronts)
    (r : ∀ k ∈ s.right.signs.fronts, k ∈ s.prior.signs.fronts)
    (peer : s.right.Peer P s.prior) (t : z ∈ (s.tags P).base.keys) :
    z ∈ s.older.base.seen.fronts ∨ z ∈ s.level.watched :=
  (v.previous l r peer t).imp (w.signs.1.2 _) (fun m => (mem_union ..).mpr (.inl m))

namespace Transition

variable {P z : Int} {b : Bool} {H h j i a n : Nat} {d e : Agenda} {t : Transition}

theorem trigger (P : Int) (b : Bool) (s : 1 ≤ i) (u : i ≤ t.keep) :
    (t.sites P b i).base.onSet =
      ((t.signals P b).applyTo i (t.prior.site i).base.onSet).union
        (t.sites P b i).base.seen.fronts := by
  rw [stay P b s u]; rfl

theorem Prepared.watch (v : t.Prepared P b H h j d e a n)
    (s : 1 < i) (u : i ≤ t.keep+1) :
    ∀ z ∈ (t.sites P b i).edge.data.watched, z ∈ (t.sites P b (i-1)).base.onSet := by
  rw [whereAt P b (by omega) u,trigger P b (by omega) (by omega : i-1 ≤ t.keep)]
  intro z c
  apply (mem_union ..).mpr
  left
  by_cases q : i ≤ t.keep
  · have y := v.old.state.watch _ s (Nat.le_trans q v.next.stop)
    cases i with
    | zero => contradiction
    | succ i => exact Relay.opening (t.signals P b) q y c
  rw [show i=t.keep+1 by omega] at c ⊢
  exact Relay.atEnd (t.signals P b) _ (.inl c)

theorem Prepared.raw (v : t.Prepared P b H h j d e a n)
    (s : 1 < i) (q : i ≤ t.keep) (m : z ∈ (t.sites P b i).base.seen.fronts) :
    z ∈ (t.sites P b (i-1)).base.onSet := by
  have o : 1 ≤ i-1 := by omega
  have k : i-1 ≤ t.keep := by omega
  have d₁ := Nat.le_trans q v.next.stop
  have e₁ : i ≤ e.len := by rw [v.next.len]; omega
  have c := v.step (by omega) q
  have f := v.step o k
  have g := f.raised v.old.pos
  have past : z ∈ (t.prior.site i).base.seen.fronts ∨ z ∈ ((t.after P b i).tags P).base.keys := by
    rw [stay P b (by omega) q] at m
    exact (mem_union ..).mp m
  rcases past with old|now
  · by_cases r : (t.prior.site i).mature=true
    · exact g.carried _ (v.old.state.active _ s d₁ _ (c.start.own.full r _ old))
    have k₀ : z ∈ ((t.before i).tags P).base.keys := by
      rw [←show (t.prior.site i).base.seen.fronts = ((t.before i).tags P).base.keys from
        c.start.fits.new (Bool.eq_false_iff.mpr r)]
      exact old
    rcases c.start.earlier f.start.fits (v.old.left.includeEarlier _ s d₁)
        (v.old.right.includeEarlier _ s d₁) (v.old.right.link _ (by omega) d₁) k₀ with l|l
    · exact f.fills _ (g.seen.1.2.2 _ l)
    · exact g.carried _ (v.old.state.watch _ s d₁ _ l)
  rcases c.stop.earlier f.stop.fits (v.left.includeEarlier _ s e₁)
      (v.right.includeEarlier _ s e₁) (v.right.link _ (by omega) e₁) now with l|l
  · exact f.fills _ l
  · exact v.watch s (by omega) _ l

end Transition
end Two
