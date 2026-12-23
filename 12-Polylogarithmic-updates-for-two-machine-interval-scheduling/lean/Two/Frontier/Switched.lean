module
public import Two.Frontier.Mirrors
public import Two.Frontier.Switch

@[expose] public section
namespace Two
open Keys

variable {P : Int} {a A : Duo} {l : Duo.Book} {s : Keys} {f g : Int → Int}

theorem Release.adj_le (hp : 0<P) (c : Circle P f) (v : Circle P g)
    (h : Release P s f g) (y : Int) : adj P g y ≤ adj P f y :=
  (Two.adj_le hp c ..).mpr (Int.le_trans (h.le _) (adj_at hp v y))

theorem Release.reverse (hp : 0<P) (c : Circle P f) (v : Circle P g)
    (n : Inside P s) (h : Release P s f g) (y : Int) :
    floorSample P s (adj P f) y (adj P g y) = adj P f y := by
  have b := h.adj_le hp c v y
  have q := c.adjoint hp
  apply Int.le_antisymm
  · exact floor_right hp n q b (fun _ _ h => q.mono h)
  have l := floor_base P s (adj P f) y (adj P g y)
  rcases Int.lt_or_eq_of_le b with e|e
  · have r := adj_at hp c y
    have t := Two.adj_le hp v (adj P f y) y
    have m := h.whereAt (adj P f y) (by omega)
    exact Int.le_trans ((Two.adj_le hp c ..).mpr (Int.le_refl _)) (floor_left hp n q m r _)
  omega

/-- Also carry the preceding forward value at the new rightmost
input. A strict extension lets us use y itself as the upper bound. -/
theorem Release.advance (hp : 0<P) (c : Circle P f) (v : Circle P g)
    (n : Inside P s) (h : Release P s f g) (y : Int) :
    overlay P (fun _ => if adj P f y ≤ adj P g y then g (adj P g y) else y)
      s (adj P f) (adj P f y) = f (adj P f y) := by
  have b := h.adj_le hp c v y
  have e := congrFun (overlay_eq hp c n h.le h.whereAt) (adj P f y)
  have k : min (g (adj P f y)) y =
      if adj P f y ≤ adj P g y then g (adj P g y) else y := by
    have := Two.adj_le hp v (adj P f y) y
    split
    next r => rw [Int.le_antisymm r b]; exact Int.min_eq_left (adj_at hp v _)
    next r => omega
  have := adj_at hp c y
  rw [←k]
  unfold overlay at *
  dsimp only at *
  split at e <;> rename_i r
  · rw [ite_eq_left r]; omega
  · rw [ite_eq_right r]; omega

namespace Duo

/-- Between the adjoint of D and that of F, the old first output is
constant. This also characterizes the adjoint of the selected map. -/
theorem Ok.flat (hp : 0<P) (c : a.Ok P) {x y : Int}
    (p : x ≤ adj P a.f y) (q : adj P a.d y < x) : a.f x = floorOut P a.f y := by
  apply Int.le_antisymm (c.base.mono p)
  apply Int.le_of_not_gt
  intro h
  have t := (adj_le hp c.high x y).mpr (Int.le_trans (c.gap h) (adj_at hp c.base y))
  omega

theorem Ok.mode_adj (hp : 0<P) (c : a.Ok P) (s : Keys) (y : Int) :
    adj P (Duo.mode P a s) y =
      if Supports P s (floorOut P a.f y) then adj P a.d y else adj P a.f y := by
  have z := c.mode s
  have t := adj_at hp z y
  have p := (adj_le hp c.base ..).mpr (Int.le_trans (c.mode_le _).1 t)
  have q := (adj_le hp z ..).mpr (Int.le_trans (c.mode_le _).2 (adj_at hp c.high y))
  split
  next e =>
    apply Int.le_antisymm _ q
    by_cases w : adj P a.d y < adj P (Duo.mode P a s) y
    · rw [Duo.mode,ite_eq_left (by rw [c.flat hp p w]; exact e)] at t
      exact (adj_le hp c.high ..).mpr t
    omega
  next e =>
    apply Int.le_antisymm p
    unfold floorOut at e
    rw [adj_le hp z,Duo.mode,ite_eq_right e]
    exact adj_at hp c.base _

def adjustment (P : Int) (l : Book) (a : Duo) (p q z : Int) :=
  if Supports P l.mid z then q else min p (floorSample P l.base (adj P a.f) (z-1) q)

theorem Covers.backHigh (hp : 0<P) (q : Covers P a A l) (c : a.Ok P) (v : A.Ok P)
    (n : Inside P l.all) (m : Inside P l.base) (y : Int) :
    floorSample P l.all (adj P a.d) y
      (adjustment P l a (adj P A.f y) (adj P A.d y) (floorOut P A.f y)) = adj P a.d y := by
  let z := floorOut P A.f y
  let b := adjustment P l a (adj P A.f y) (adj P A.d y) z
  have d : adj P A.d y ≤ adj P a.d y :=
    (adj_le hp c.high ..).mpr (Int.le_trans (q.hi _) (adj_at hp v.high y))
  have f : adj P A.d y ≤ adj P A.f y :=
    (adj_le hp v.base ..).mpr (Int.le_trans (v.le _) (adj_at hp v.high y))
  have e : adj P A.d y ≤ b := by
    unfold b adjustment
    split
    · exact Int.le_refl _
    exact Int.le_min.mpr ⟨f,floor_base ..⟩
  have t := c.high.adjoint hp
  have g := c.base.adjoint hp
  have lz : z≤y := adj_at hp v.base y
  apply Int.le_antisymm
  · apply floor_right hp n t _ (fun _ _ h => t.mono h)
    change b ≤ _
    by_cases h : b ≤ adj P A.d y
    · exact Int.le_trans h d
    have u : ¬Supports P l.mid z := by
      intro w
      apply h
      rw [show b=adj P A.d y from ite_eq_left w]
      exact Int.le_refl _
    have a₀ : b = min (adj P A.f y)
        (floorSample P l.base (adj P a.f) (z-1) (adj P A.d y)) := ite_eq_right u
    have p : b ≤ adj P A.f y := by rw [a₀]; exact Int.min_le_left ..
    have w : A.f b=z := v.flat hp p (by omega)
    have r : b ≤ max (adj P A.d y) (adj P a.f (z-1)) := by
      rw [a₀]
      exact Int.le_trans (Int.min_le_right ..) (floor_right hp m g (Int.le_max_left ..)
        (fun _ _ t => Int.le_trans (g.mono t) (Int.le_max_right ..)))
    have y₁ := (adj_le hp c.base b (z-1)).mp (by omega)
    apply (adj_le hp c.high ..).mpr
    apply Int.le_of_not_gt
    intro hy
    exact u (w ▸ q.inner b (by omega) (by omega))
  have u : b ≤ floorSample P l.all (adj P a.d) y b := floor_base ..
  let x := adj P a.d y
  change x ≤ floorSample P l.all (adj P a.d) y b
  by_cases w : x ≤ adj P A.d y
  · exact Int.le_trans w (Int.le_trans e u)
  have r : a.d x ≤ y := adj_at hp c.high y
  by_cases k : Supports P l.all (a.d x)
  · exact Int.le_trans ((adj_le hp c.high x _).mpr (Int.le_refl _))
      (floor_left hp n t k r b)
  have lt : a.d x < A.d x := by have := adj_le hp v.high x y; omega
  have h₁ : ¬Supports P l.base (a.d x) :=
    fun h => k ((mem_union ..).mpr (.inl ((mem_union ..).mpr (.inl h))))
  have h₂ : ¬Supports P l.mid (a.d x) :=
    fun h => k ((mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr h))))
  have h₃ : a.d x=A.f x := by
    apply Classical.byContradiction
    intro neq
    exact k ((mem_union ..).mpr (.inr (q.extra _ lt neq)))
  have p := (adj_le hp v.base x y).mpr (by omega)
  have z₁ : A.f x=z := v.flat hp p (by omega)
  have h₄ := (q.touch x lt).resolve_right h₁
  have h₅ : a.f x < z := by
    have := q.lo x
    have : a.f x ≠ a.d x := fun g => h₁ (g ▸ h₄)
    omega
  have h₆ := floor_left hp m g h₄ (show a.f x ≤ z-1 by omega) (adj P A.d y)
  apply Int.le_trans _ u
  rw [show b = min (adj P A.f y)
      (floorSample P l.base (adj P a.f) (z-1) (adj P A.d y)) from
        ite_eq_right (by rw [←z₁,←h₃]; exact h₂)]
  exact Int.le_min.mpr ⟨p, Int.le_trans ((adj_le hp c.base x _).mpr (Int.le_refl _)) h₆⟩

end Duo
end Two
