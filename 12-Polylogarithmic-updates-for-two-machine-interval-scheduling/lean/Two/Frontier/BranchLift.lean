module
public import Two.Frontier.Surplus

@[expose] public section

namespace Two
namespace Duo
open Keys

variable {P : Int} {a A : Duo} {l : Book} {s t : Keys}

theorem Covers.higher (q : Covers P a A l) (upper : A.Ok P)
    (inherit : ∀ y, Supports P s y → Supports P t y)
    (openUp : ∀ y, Supports P l.mid y → Supports P t y) (x : Int) :
    mode P a s x ≤ mode P A t x := by
  have := q.lo x
  have := q.hi x
  have h := upper.mode_le (s:=t) x
  rw [mode]
  split
  next e =>
    by_cases d : A.f x < a.d x
    · have g : Supports P t (A.f x) := by
        rcases Int.lt_or_eq_of_le (q.lo x) with u|u
        · exact openUp _ (q.inner _ u d)
        · rw [←u]; exact inherit _ e
      rw [mode,ite_eq_left g]
      omega
    omega
  omega

theorem Covers.diff (q : Covers P a A l) (upper : A.Ok P) (x : Int)
    (e : mode P a s x < mode P A t x) :
    Supports P l.base (mode P a s x) ∨ Supports P l.endpts (mode P a s x) ∨
      Supports P t (mode P a s x) := by
  have u := upper.mode_le (s:=t) x
  have g : mode P A t x ≤ A.f x ∨ Supports P t (A.f x) := by
    rw [mode]; split <;> simp [*]
  have h₀ := q.lo x
  have h₁ := q.hi x
  by_cases b : Supports P s (a.f x)
  · rw [mode,ite_eq_left b] at e ⊢
    by_cases same : a.d x = A.f x
    · right; right; rw [same]; exact g.resolve_left (by omega)
    · exact .inr (.inl (q.extra _ (by omega) same))
  · rw [mode,ite_eq_right b] at e ⊢
    rcases Int.lt_or_eq_of_le h₀ with m|m
    · exact .inl (q.shift _ m)
    right; right; rw [m]; exact g.resolve_left (by omega)

/-- Changes of the upper coordinate under a single erasure. -/
theorem Covers.exception (q : Covers P a A l) (m : a.Ok P) (x : Int) (h : a.d x < A.d x) :
    Supports P l.endpts (a.d x) ∨ Supports P l.base (a.d x) ∨
      a.f x < A.f x ∧ a.d x = A.f x := by
  by_cases e : a.d x = A.f x
  · rcases Int.lt_or_eq_of_le (m.le x) with k|k
    · exact .inr (.inr ⟨by omega,e⟩)
    · right; left
      rcases q.touch x h with z|z
      · rwa [←k]
      exact z
  exact .inl (q.extra _ h e)

theorem Covers.release (q : Covers P a A l) (m : a.Ok P) (upper : A.Ok P)
    (x : Int) (e : mode P a s x < mode P A t x) :
    Supports P l.base (mode P a s x) ∨ Supports P l.endpts (mode P a s x) ∨
      Supports P (t.diff s) (mode P a s x) ∨
      (a.f x < A.f x ∧ mode P a s x = A.f x ∧ Supports P t (A.f x)) := by
  rcases q.diff upper x e with k|k|k
  · exact .inl k
  · exact .inr (.inl k)
  by_cases h : Supports P s (mode P a s x)
  · by_cases b : Supports P s (a.f x)
    · rw [mode,ite_eq_left b] at e k ⊢
      rcases q.exception m x (Int.lt_of_lt_of_le e (upper.mode_le x).2) with z|z|⟨z,g⟩
      · exact .inr (.inl z)
      · exact .inl z
      · rw [g] at k
        exact .inr (.inr (.inr ⟨z,g,k⟩))
    · rw [mode,ite_eq_right b] at h
      contradiction
  · exact .inr (.inr (.inl ((mem_diff ..).mpr ⟨k,h⟩)))

theorem Covers.adjacent (hp : 0 < P) (m : a.Ok P) (q : Covers P a A l)
    {x y : Int} (e : a.f x < A.f x) (h : A.f x ≤ a.d x)
    (v : a.f y = A.f x) :
    A.f x = nextOut P a.f (a.f x) ∧ Supports P l.base (a.f x) := by
  have lo := adj_next hp m.base (a.f x)
  have u : a.f x < nextOut P a.f (a.f x) := lo
  have p := nextOut_le hp m.base (show a.f x < a.f y by omega)
  unfold nextOut at *
  have r := m.gap lo
  exact ⟨by omega,q.shift _ e⟩

end Duo
end Two
