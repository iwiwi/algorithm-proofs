module
public import Two.Frontier.Slope

@[expose] public section

namespace Two
namespace Duo
open Keys

/-- Output catalogs for passing from an older view to a younger one. -/
structure Book where
  base : Keys
  mid : Keys
  endpts : Keys

abbrev Supports (P : Int) (s : Keys) (y : Int) := y%P ∈ s

structure Covers (P : Int) (a A : Duo) (l : Book) : Prop where
  lo : ∀ x, a.f x ≤ A.f x
  hi : ∀ x, a.d x ≤ A.d x
  shift : ∀ x, a.f x < A.f x → Supports P l.base (a.f x)
  touch : ∀ x, a.d x < A.d x →
    Supports P l.base (a.f x) ∨ Supports P l.base (a.d x)
  inner : ∀ x, a.f x < A.f x → A.f x < a.d x → Supports P l.mid (A.f x)
  extra : ∀ x, a.d x < A.d x → a.d x ≠ A.f x → Supports P l.endpts (a.d x)

/-- One product step may retain additional catalog entries from its past. -/
structure Feeds (P : Int) (a b B : Duo) (l r z : Book) : Prop where
  one : ∀ x, Supports P l.base x → Supports P z.base (b.f x)
  two : ∀ x, Supports P r.base x → Supports P z.base x
  three : ∀ x, Supports P l.mid x → Supports P z.mid (B.f x)
  four : ∀ x, Supports P r.mid x → Supports P z.mid x
  five : ∀ x, Supports P r.base x → Supports P z.mid (B.f (through P a b x))
  six : ∀ x, Supports P l.endpts x → Supports P z.endpts (b.f x)
  seven : ∀ x, Supports P r.endpts x → Supports P z.endpts x
  eight : ∀ x, Supports P l.base x → Supports P z.endpts (b.d x)
  nine : ∀ x, Supports P l.base x → Supports P z.endpts (b.d (prev P a x))
  ten : ∀ x, Supports P r.base x ∨ Supports P r.mid x →
    Supports P z.endpts (b.d (through P a B x))
  eleven : ∀ x, Supports P r.base x → Supports P z.endpts x

variable {P : Int} {a b A B : Duo} {l r z : Book}

theorem Covers.query (q : Covers P a A l) (upper : A.Ok P) (x : Int)
    (out : ¬Supports P l.endpts (a.d x)) (base : ¬Supports P l.base (a.d x))
    (mid : ¬Supports P l.mid (a.d x)) :
    a.d x = if a.f x < A.f x ∧ ¬Supports P l.mid (A.f x) then A.f x else A.d x := by
  have le := q.hi x
  split
  next h =>
    by_cases t : a.d x < A.d x
    · exact Classical.byContradiction fun n => out (q.extra x t n)
    have h₁ := Int.le_of_not_gt (fun k => h.2 (q.inner x h.1 k))
    have h₂ := upper.le x
    omega
  next h =>
    by_cases t : a.d x < A.d x
    · have e : a.d x = A.f x := Classical.byContradiction fun n => out (q.extra x t n)
      have g := (q.touch x t).resolve_right base
      have u := q.lo x
      have h₀ : a.f x ≠ A.f x := fun eq => base (by rw [e,←eq]; exact g)
      exact False.elim (h ⟨by omega, by rwa [←e]⟩)
    omega

theorem Covers.cat (hp : 0 < P) (u : a.Ok P) (v : b.Ok P)
    (U : A.Ok P) (V : B.Ok P) (i : Covers P a A l) (j : Covers P b B r)
    (w : Feeds P a b B l r z) : Covers P (a.cat b) (A.cat B) z := by
  have e (x : Int) : b.f (a.f x) ≤ B.f (A.f x) :=
    Int.le_trans (v.base.mono (i.lo x)) (j.lo _)
  have k (x : Int) (t : b.f (a.f x) < B.f (A.f x)) :
      Supports P z.base (b.f (a.f x)) := by
    rcases Int.lt_or_eq_of_le (i.lo x) with y|y
    · exact w.one _ (i.shift x y)
    · exact w.two _ (j.shift _ (by rw [←y] at t; exact t))
  have d (x : Int) (h : b.f (a.d x) < b.d (a.f x)) : b.f (a.f x) = b.f (a.d x) := by
    rcases Int.lt_or_eq_of_le (v.base.mono (u.le x)) with p|p
    · have := v.gap p; omega
    exact p
  constructor
  · exact e
  · intro x
    have := Int.le_trans (v.base.mono (i.hi x)) (j.lo _)
    have := Int.le_trans (v.high.mono (i.lo x)) (j.hi _)
    simp only [Duo.cat]
    omega
  · exact k
  · intro x t
    simp only [Duo.cat] at t ⊢
    by_cases y : a.f x < A.f x
    · exact .inl (w.one _ (i.shift x y))
    have ef := Int.le_antisymm (i.lo x) (Int.not_lt.mp y)
    have tx (h : Supports P r.base (b.f (a.d x))) :
        Supports P z.base (b.f (a.f x)) ∨
        Supports P z.base (max (b.f (a.d x)) (b.d (a.f x))) := by
      rcases Int.le_total (b.d (a.f x)) (b.f (a.d x)) with p|p
      · right; rw [Int.max_eq_left p]; exact w.two _ h
      rcases Int.lt_or_eq_of_le p with q|q
      · left; rw [d _ q]; exact w.two _ h
      · right; rw [Int.max_eq_left (by omega)]; exact w.two _ h
    rw [← ef] at t
    by_cases q : b.f (a.d x) < B.f (A.d x)
    case neg =>
      have gt : b.d (a.f x) < B.d (a.f x) := by omega
      rcases j.touch _ gt with c|c
      · exact .inl (w.two _ c)
      rcases Int.le_total (b.f (a.d x)) (b.d (a.f x)) with p|p
      · right; rw [Int.max_eq_right p]; exact w.two _ c
      have e₀ : b.f (a.d x) < B.d (a.f x) := by omega
      have f₀ := V.base.mono (show a.f x ≤ A.d x by rw [ef]; exact U.le x)
      rcases Int.lt_or_eq_of_le f₀ with f|f
      · have := V.gap f; omega
      have z' := v.le (a.f x)
      rcases Int.lt_or_eq_of_le (j.lo (a.f x)) with b'|b'
      · exact .inl (w.two _ (j.shift _ b'))
      have := v.base.mono (u.le x)
      have := Int.le_trans (j.lo (a.d x)) (V.base.mono (i.hi x))
      right; rw [Int.max_eq_right (by omega)]; exact w.two _ c
    rcases Int.lt_or_eq_of_le (i.hi x) with p|p
    · rcases i.touch x p with h|h
      · exact .inl (w.one _ h)
      rcases Int.le_total (b.d (a.f x)) (b.f (a.d x)) with c|c
      · right; rw [Int.max_eq_left c]; exact w.one _ h
      rcases Int.lt_or_eq_of_le c with g|g
      · left; rw [d _ g]; exact w.one _ h
      · right; rw [Int.max_eq_left (by omega)]; exact w.one _ h
    · exact tx (j.shift _ (by rw [←p] at q; exact q))
  · intro x l h
    simp only [Duo.cat] at l h ⊢
    by_cases c : B.f (A.f x) < b.d (a.f x)
    · have ne : b.f (A.f x) < B.f (A.f x) := by
        rcases Int.lt_or_eq_of_le (j.lo (A.f x)) with p|p
        · exact p
        have := v.gap (show b.f (a.f x) < b.f (A.f x) by omega); omega
      exact w.four _ (j.inner _ ne (Int.lt_of_lt_of_le c (v.high.mono (i.lo x))))
    have lt : A.f x < a.d x := Int.lt_of_not_ge (fun p => by
      have := Int.le_trans (v.base.mono p) (j.lo _)
      omega)
    rcases Int.lt_or_eq_of_le (i.lo x) with t|t
    · exact w.three _ (i.inner _ t lt)
    · rw [← t] at l h c ⊢
      have a' := w.five _ (j.shift _ l)
      rw [u.last hp v (by omega : b.f (a.f x) < b.f (a.d x))] at a'
      exact a'
  · intro x h n
    simp only [Duo.cat] at h n ⊢
    rcases Int.le_total (b.d (a.f x)) (b.f (a.d x)) with c|c
    · rw [Int.max_eq_left c] at h n ⊢
      rcases Int.lt_or_eq_of_le (j.lo (a.d x)) with d'|d'
      · exact w.eleven _ (j.shift _ d')
      have k : a.d x ≠ A.f x := fun t => n (by rw [d',t])
      rcases Int.lt_or_eq_of_le (i.hi x) with p|p
      · exact w.six _ (i.extra _ p k)
      rw [p] at d'
      have z₀ : b.f (a.d x) = B.f (A.d x) := by rw [p]; exact d'
      have k₁ := V.base.mono (U.le x)
      have k₂ := V.le (A.f x)
      have gt : B.f (A.f x) < B.f (A.d x) := by omega
      have := V.gap gt
      omega
    rw [Int.max_eq_right c] at h n ⊢
    rcases Int.lt_or_eq_of_le (i.lo x) with q|q
    · exact w.eight _ (i.shift _ q)
    have r' : b.d (a.f x) ≠ B.f (a.f x) := by rw [←q] at n; exact n
    rcases Int.lt_or_eq_of_le (j.hi (a.f x)) with lt|lt
    · exact w.seven _ (j.extra _ lt r')
    by_cases g : b.f (a.d x) = b.d (a.f x)
    · have e' : b.f (a.d x) ≠ B.f (A.f x) := by omega
      rcases Int.lt_or_eq_of_le (j.lo (a.d x)) with p|p
      · rw [←g]; exact w.eleven _ (j.shift _ p)
      rcases Int.lt_or_eq_of_le (i.hi x) with t|t
      · rw [←g]; exact w.six _ (i.extra _ t (fun e => e' (by rw [p,e])))
      · rw [t] at p
        have := V.le (a.f x)
        have z₀ : b.f (a.d x) = B.f (A.d x) := by rw [t]; exact p
        have := V.base.mono (U.le x)
        have g' : B.f (A.f x) < B.f (A.d x) := by omega
        have := V.gap g'
        omega
    have ne := d _ (by omega : b.f (a.d x) < b.d (a.f x))
    rcases Int.lt_or_eq_of_le (i.hi x) with p|p
    · rcases i.touch _ p with b₁|b₁
      · exact w.eight _ b₁
      rcases Int.lt_or_eq_of_le (u.le x) with h'|h'
      · have m := w.nine _ b₁
        rwa [u.before hp h'] at m
      · rw [h']; exact w.eight _ b₁
    rw [←q,←p] at h
    have := V.le (a.f x)
    have gt : B.f (a.f x) < B.f (a.d x) := by omega
    have m := w.ten (B.f (a.f x)) (by
      rcases Int.lt_or_eq_of_le (j.lo (a.f x)) with c|c
      · exact .inr (j.inner _ c (by omega))
      left; rw [← c,ne]
      exact j.shift _ (by omega))
    rwa [show through P a B (B.f (a.f x)) = a.f x from u.last hp V gt] at m

end Duo
end Two
