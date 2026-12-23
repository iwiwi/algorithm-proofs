module
public import Two.Frontier.ReleaseRate

@[expose] public section
namespace Two
open Duo Keys

/-- Away from at most two exceptional outputs, dropping strictly below
the erasure envelope requires a completely inactive first-coordinate fiber. -/
def Settled (P : Int) (a : Duo) (u : Int → Int) : Prop :=
  ∃ e : Keys, e.size ≤ 2 ∧ ∀ x, u x < a.d x →
    Supports P e (u x) ∨ ∀ t, a.f t = a.f x → u t = a.f x

/-- The corresponding shape one level before local activation. -/
def Narrow (P : Int) (a : Duo) (u : Int → Int) : Prop :=
  ∃ (e : Keys) (g : Int → Int), e.size ≤ 4 ∧ Circle P g ∧
    ∀ x, a.f x < u x → u x < a.d x → Supports P e (u x) ∨
      (u x = g (a.f x) ∧ ∀ t, a.f t = a.f x → u t ≤ u x)

variable {P : Int} {a b : Duo} {u v : Int → Int} {l : Marks} {x : Lamp}

theorem Settled.small (z : Tags P a u l) (w : l.fronts.size+l.middle.size ≤ 2) :
    Settled P a u := by
  refine ⟨l.fronts.union l.middle,Nat.le_trans (card_union ..) w,?_⟩
  intro i t
  rcases Int.lt_or_eq_of_le (z.above i) with h|h
  · exact .inl ((mem_union ..).mpr (.inr (z.mid i h t)))
  by_cases r : Supports P l.fronts (a.f i)
  · exact .inl ((mem_union ..).mpr (.inl (by rwa [←h])))
  right
  intro j e
  rcases Int.lt_or_eq_of_le (z.above j) with k|k
  · exact False.elim (r (e ▸ z.low _ k))
  exact k.symm.trans e

theorem Settled.mixed (h : x.Ok P) (s : ∀ z ∈ x.seen.fronts, z ∈ x.onSet) :
    Settled P x.duo (x.mixed P) := by
  refine ⟨empty,by decide,fun i e => .inr ?_⟩
  have f : ¬ Supports P x.onSet (x.duo.f i) := by
    intro m
    rw [Lamp.mixed,Lamp.q,mode,ite_eq_left m] at e
    omega
  intro j t
  have n : ¬ Supports P x.onSet (x.duo.f j) := by rwa [t]
  have u := Int.le_of_not_gt (fun y => n (s _ (h.flags.low _ y)))
  rw [Lamp.mixed,Lamp.q,mode,ite_eq_right n,Int.max_eq_right u,t]

theorem Settled.cat (hp : 0 < P) (m : a.Ok P) (n : b.Ok P)
    (cu : Circle P u) (cv : Circle P v) (lo : ∀ z, a.f z ≤ u z) (hi : ∀ z, b.f z ≤ v z)
    (i : Settled P a u) (j : Settled P b v) :
    Narrow P (a.cat b) (fun z => v (u z)) := by
  obtain ⟨l,ll,il⟩ := i
  obtain ⟨r,rr,jr⟩ := j
  refine ⟨r.union (transmit P v l), fun z => v (through P a b z),
    Nat.le_trans (card_union ..) (by have := transmit_size P v l; omega),
    (m.through hp n).cat cv,?_⟩
  intro z low top
  simp only [Duo.cat] at top low ⊢
  by_cases q : v (u z) < b.d (a.f z)
  · have w := hi (u z)
    have e : b.f (a.f z) = b.f (u z) := by
      rcases Int.lt_or_eq_of_le (n.base.mono (lo z)) with h|h
      · have := n.gap h; omega
      · exact h
    rcases jr (u z) (Int.lt_of_lt_of_le q (n.high.mono (lo z))) with l|l
    · exact .inl ((mem_union ..).mpr (.inl l))
    · have := l _ rfl; omega
  have y : v (u z) < b.f (a.d z) := by omega
  have w : u z < a.d z := Int.lt_of_not_ge fun e =>
    Int.not_le_of_gt y (Int.le_trans (n.base.mono e) (hi _))
  rcases il _ w with l|l
  · exact .inl ((mem_union ..).mpr (.inr (trans_hit cv l)))
  have t := l z rfl
  right
  refine ⟨by rw [m.last hp n (Int.lt_trans low y),t],?_⟩
  intro k e
  by_cases d : k ≤ z
  · exact cv.mono (cu.mono d)
  rcases Int.lt_or_eq_of_le (m.base.mono (show z ≤ k by omega)) with f|f
  · have := n.base.mono (m.gap f)
    omega
  rw [l k f.symm,t]
  exact Int.le_refl _

end Two
