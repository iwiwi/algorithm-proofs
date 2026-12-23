module
public import Two.Frontier.LightCount
public import Two.Frontier.CountMerge

@[expose] public section
namespace Two
open Keys Duo Change Lamp

def Face.limit (P : Int) (H h n : Nat) (x : Face) :=
  Duo.Bounded P x.duo x.val x.signs.fronts (h * amp H 18 0 n + 3)

theorem Face.small {P : Int} {x : Face} (g : x.Good P) (t : x.signs.Tiny) (H h n : Nat) :
    x.limit P H h n := by
  apply (Tags.count (f:=x.signs.fronts) (g:=x.signs.high) g.tags).more
  have := t.1
  have := t.2.1
  omega

namespace Lamp

variable {P : Int} {x : Lamp} {m n : Nat} {l r f d : Keys}

theorem Ok.funding (p : 0<P) (g : x.Ok P) (h : Duo.Bounded P x.duo x.raw l n) :
    x.fund P ≤ n+11*x.onSet.size := by
  obtain ⟨s,t,v,_,lim⟩ := h
  have a : (x.hollow P).size ≤ s.size := by
    apply card_mono
    intro z m
    have u := g.inside.2.1 z ((mem_keep ..).mp m).1
    obtain ⟨i,y,b,w⟩ := (g.hollow p z).mp (by
      unfold Supports; rw [Int.emod_eq_of_lt u.1 u.2]; exact m)
    have j : x.duo.d i=z := by
      unfold Lamp.q Duo.mode at y
      split at y <;> omega
    have k := v.high i (by omega)
    unfold Supports at k
    rwa [j,Int.emod_eq_of_lt u.1 u.2] at k
  have b : (x.ledge P).size ≤ (x.live P).size :=
    card_mono fun _ h => ((mem_keep ..).mp h).1
  have c : (x.live P).size ≤ x.onSet.size :=
    card_mono fun _ h => ((mem_keep ..).mp h).1
  unfold fund
  omega

theorem Ok.expose (p : 0<P) (g : x.Ok P) (h : Duo.Bounded P x.duo x.raw l n)
    (b : Bool) (c : Tags P x.duo (x.light P b) ⟨r,f,d⟩) :
    Duo.Bounded P x.duo (x.light P b) r (n+(r.diff l).size) := by
  obtain ⟨s,t,v,j,a⟩ := h
  have u (i : Int) (m : x.duo.d i<x.light P b i) : x.duo.d i < x.raw i := by
    cases b
    · exact m
    have y : x.light P true i ≤ max (x.raw i) (x.q P i) := (g.uncap p).moves.le _
    have z : x.q P i ≤ x.duo.d i := (g.jobs.mode_le _).2
    omega
  have sub (z : Int) (k : z ∈ r) : z ∈ s.union (r.diff l) := by
    by_cases h : z ∈ l
    · exact (mem_union ..).mpr (.inl (j _ h))
    exact (mem_union ..).mpr (.inr ((mem_diff ..).mpr ⟨k,h⟩))
  refine ⟨s.union (r.diff l),t,⟨fun i w => sub _ (c.low i w),?_,?_⟩,sub,?_⟩
  · exact fun i h => (mem_union ..).mpr (.inl (v.high i (u i h)))
  · intro i w z
    apply v.twice i w
    rw [w]; exact u i (by omega)
  have := card_union s (r.diff l)
  omega

end Lamp

namespace Station
variable {P : Int} {b : Bool} {H h f i k a c u : Nat} {s : Station}

theorem Account.extraLow (v : s.Ready P b) (g : s.site.mature=true)
    (m : Account P b s R E a c u) :
    (s.marks.fronts.diff (s.tags P).base.keys).size ≤ E+s.site.base.spill.size+1 := by
  have q : ∀ z ∈ (s.tags P).base.keys, z ∈ s.raw.fronts := v.fits.signs.1.2
  have w : ∀ z ∈ (s.tags P).base.keys, z ∈ s.marks.fronts :=
    fun z e => (v.own.hot g).2.1 _ ((mem_union ..).mpr (.inl (q _ e)))
  have := card_remainder q
  have := card_remainder w
  have := union_spill s
  have := m.lift
  have := m.orphan
  omega

theorem Account.labels (hp : 0<P) (p : Large H) (len : h+1 ≤ H)
    (x : s.left.limit P H h i) (y : s.right.limit P H h k) (e : i+k ≤ f)
    (l : s.left.Good P) (r : s.right.Good P)
    (hot : s.site.mature → 1 ≤ f) (v : s.Ready P b)
    (extra : s.site.base.spill.size ≤ amp H 16 0 f+1)
    (m : Account P b s (amp H 5 1 f) (amp H 5 0 f) a c u) :
    (s.site.face P b).limit P H (h+1) f ∧
    s.site.base.fund P ≤ amp H 19 1 f+6+11*s.active.size := by
  have paid : Duo.Bounded P s.site.base.duo s.site.base.raw (s.tags P).base.keys
      (h*amp H 18 0 i+3+(h*amp H 18 0 k+3)) := by
    rw [v.fits.duo,v.fits.raw]
    exact Duo.Bounded.product (u:=s.left.val) (v:=s.right.val) hp l.ok.core r.ok.core x y l.ok.above r.ok.residual
  have := amp_dist H h 18 0 e
  constructor
  · cases g : s.site.mature with
    | false => exact Face.small v.own.view (v.own.cold g).2.2 _ _ _
    | true =>
      have tag := v.own.view.tags
      apply (v.own.base.expose hp paid b tag).more
      have z := m.extraLow v g
      change _ + (s.marks.fronts.diff (s.tags P).base.keys).size ≤ _
      have := p.raise (show 5 ≤ 16 by decide) (show 0 ≤ 0 by decide) f
      have := p.boost 16 0 f
      have := p.boost 17 0 f
      have := p.minAmp 16 0 f
      have := amp_inc H h 18 0 f
      have := hot g
      simp only [Nat.reduceAdd] at *
      omega
  refine Nat.le_trans (v.own.base.funding hp paid) (Nat.add_le_add_right ?_ _)
  have z := amp_hm (Nat.le_trans (Nat.le_succ _) len) 18 0 f
  simp only [Nat.reduceAdd] at z
  omega

end Station
end Two
