module
public import Two.Frontier.Coupled

@[expose] public section
namespace Two
namespace Duo
open Keys

/-- Comparisons with a scalar lying above the first coordinate.
The first two sets index lower values. The last indexes intermediate values. -/
structure Marks where
  fronts : Keys
  high : Keys
  middle : Keys

structure Tags (P : Int) (a : Duo) (u : Int → Int) (l : Marks) : Prop where
  above : ∀ x, a.f x ≤ u x
  low : ∀ x, a.f x < u x → Supports P l.fronts (a.f x)
  high : ∀ x, a.d x < u x → Supports P l.high (a.d x)
  mid : ∀ x, a.f x < u x → u x < a.d x → Supports P l.middle (u x)

structure Sends (P : Int) (a b : Duo) (v : Int → Int) (l r z : Marks) : Prop where
  one : ∀ y, Supports P l.fronts y → Supports P z.fronts (b.f y)
  two : ∀ y, Supports P r.fronts y → Supports P z.fronts y
  three : ∀ y, Supports P l.high y → Supports P z.high (b.f y)
  four : ∀ y, Supports P r.high y → Supports P z.high y
  five : ∀ y, Supports P l.fronts y → Supports P z.high (b.d y)
  six : ∀ y, Supports P r.fronts y → Supports P z.high y
  seven : ∀ y, Supports P l.middle y → Supports P z.middle (v y)
  eight : ∀ y, Supports P r.middle y → Supports P z.middle y
  nine : ∀ y, Supports P z.fronts y → Supports P z.middle (v (through P a b y))

variable {P : Int} {a b : Duo} {u v : Int → Int} {l r z : Marks}

theorem Tags.cat (hp : 0 < P) (i : a.Ok P) (j : b.Ok P)
    (cu : Circle P v) (m : Tags P a u l) (n : Tags P b v r)
    (t : Sends P a b v l r z) : Tags P (a.cat b) (fun x => v (u x)) z := by
  have low (x : Int) (lt : b.f (a.f x) < v (u x)) : Supports P z.fronts (b.f (a.f x)) := by
    rcases Int.lt_or_eq_of_le (m.above x) with e|e
    · exact t.one _ (m.low _ e)
    rw [e] at lt ⊢
    exact t.two _ (n.low _ lt)
  constructor
  · intro x
    exact Int.le_trans (j.base.mono (m.above x)) (n.above _)
  · exact low
  · intro x h
    simp only [Duo.cat] at h ⊢
    rcases Int.le_total (b.d (a.f x)) (b.f (a.d x)) with e|e
    · rw [Int.max_eq_left e] at h ⊢
      by_cases k : a.d x < u x
      · exact t.three _ (m.high _ k)
      · exact t.six _ (n.low _ (Int.lt_of_lt_of_le h (cu.mono (Int.not_lt.mp k))))
    · rw [Int.max_eq_right e] at h ⊢
      rcases Int.lt_or_eq_of_le (m.above x) with k|k
      · exact t.five _ (m.low _ k)
      rw [k] at h ⊢
      exact t.four _ (n.high _ h)
  · intro x a' h
    simp only [Duo.cat] at h a' ⊢
    by_cases d : v (u x) < b.d (a.f x)
    · have b₀ := j.base.mono (m.above x)
      have e : b.f (a.f x) = b.f (u x) := by
        rcases Int.lt_or_eq_of_le b₀ with q|q
        · have := j.gap q; have := n.above (u x); omega
        · exact q
      exact t.eight _ (n.mid _ (by omega) (Int.lt_of_lt_of_le d (j.high.mono (m.above x))))
    have lt : u x < a.d x := Int.lt_of_not_ge (fun q => by
      have := Int.le_trans (j.base.mono q) (n.above _)
      omega)
    rcases Int.lt_or_eq_of_le (m.above x) with k|k
    · exact t.seven _ (m.mid _ k lt)
    · have e := t.nine _ (low x a')
      rw [i.last hp j (by omega : b.f (a.f x) < b.f (a.d x)),k] at e
      exact e

def mode (P : Int) (a : Duo) (s : Keys) (x : Int) :=
  if Supports P s (a.f x) then a.d x else a.f x

theorem Ok.mode_le {s : Keys} (m : a.Ok P) (x : Int) :
    a.f x ≤ mode P a s x ∧ mode P a s x ≤ a.d x := by
  have := m.le x
  unfold mode; split <;> omega

theorem Ok.mode (m : a.Ok P) (s : Keys) : Circle P (Duo.mode P a s) where
  mono {x y} e := by
    rcases Int.lt_or_eq_of_le (m.base.mono e) with t|t
    · exact Int.le_trans (m.mode_le x).2 (Int.le_trans (m.gap t) (m.mode_le y).1)
    have := m.high.mono e
    unfold Duo.mode
    rw [t]; split <;> omega
  shift x d hd := by
    unfold Duo.mode Supports
    rw [m.base.shift _ _ hd,m.high.shift _ _ hd,shift_mod _ hd]
    split <;> rfl

theorem Tags.upper (m : Tags P a u l) (s : Keys) :
    Tags P a (fun x => max (u x) (mode P a s x)) ⟨l.fronts.union s, l.high, l.middle⟩ := by
  constructor
  · exact fun x => Int.le_trans (m.above x) (Int.le_max_left ..)
  · intro x h
    apply (mem_union ..).mpr
    by_cases k : Supports P s (a.f x)
    · exact .inr k
    · exact .inl (m.low _ (by rw [mode,ite_eq_right k] at h; omega))
  · intro x h
    have := m.above x
    exact m.high x (by unfold mode at h; split at h <;> omega)
  · intro x lo hi
    have h := m.above x
    have e : max (u x) (mode P a s x) = u x := by
      unfold mode at hi ⊢; split <;> split at hi <;> first | contradiction | omega
    rw [e] at lo hi ⊢
    exact m.mid _ lo hi

theorem Tags.below (m : Tags P a u l) (s : Keys) (x : Int) (h : u x < mode P a s x) :
    Supports P l.middle (u x) ∨ Supports P s (u x) := by
  unfold mode at h
  split at h
  next e =>
    rcases Int.lt_or_eq_of_le (m.above x) with t|t
    · exact .inl (m.mid x t h)
    · right; rwa [←t]
  · have := m.above x; omega

theorem Tags.over (m : Tags P a u l) (s : Keys) (x : Int) (h : mode P a s x < u x) :
    Supports P l.fronts (mode P a s x) ∨ Supports P l.high (mode P a s x) := by
  unfold mode at h ⊢
  split at h <;> rename_i t
  · rw [ite_eq_left t]; exact .inr (m.high _ h)
  · rw [ite_eq_right t]; exact .inl (m.low _ h)

end Duo
end Two
