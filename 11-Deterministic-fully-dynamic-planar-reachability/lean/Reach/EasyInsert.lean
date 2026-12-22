module
public import Reach.CoCorners

@[expose] public section

/-! All corners are usable across components. Within a component the two walks along the same face certify compatibility. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

namespace Gains
variable (q : Gains X Y x y)
include q

theorem bridge (a : Layout X) (l : planar Y)
    (p : ¬Path (ground X) x y) (mx : used X x) (my : used X y) : inserted a Y x y := by
  obtain ⟨d,f⟩ := a.top x mx
  obtain ⟨c,g⟩ := a.top y my
  obtain ⟨i,h⟩ := at_label (d:=d) mx
  obtain ⟨j,k⟩ := at_label (d:=c) my
  have sep (i j) : d.p i ≠ c.p j := by
    intro eq
    have t := (d.edge i).1
    rw [eq] at t
    exact p (t.trans ((ground_both X).rev (c.edge j).1))
  have base := (as_rays d f).union (as_rays c g) sep
  have e : (d.s.union c.s).mass + 8 ≤ (d.s.union c.s).score := by
    rw [Rig.mass_union,Rig.score_union]
    have v := d.flat
    have w := c.flat
    unfold Rig.flat at v w
    omega
  have hi : Sum.elim d.p c.p (.inl i) = x := h
  have kj : Sum.elim d.p c.p (.inr j) = y := k
  obtain ⟨star,flat⟩ := split_chord base.star hi kj q.added.1 e
  have w := base.chord q.miss_part _ _ star
  obtain ⟨t,z,u⟩ := q.install_at a l hi kj w (.inl (.inl i)) flat
  exact ⟨t,_,_,hi,kj,z,u⟩

theorem separate (a : Layout X) (l : planar Y) (p : ¬Path (ground X) x y) :
    inserted a Y x y ∨ inserted a Y y x := by
  by_cases i : used X x
  · by_cases j : used X y
    · exact .inl (q.bridge a l p i j)
    exact .inl (q.isolated_right a l i j)
  by_cases j : used X y
  · exact .inr (q.swap.isolated_right a l j i)
  exact .inl (q.isolated_both a l i j)

end Gains

theorem inserted.step (z : inserted a Y x y) :
    ∃ b : Layout Y, PlaneSteps a.atlas b.atlas 6 := by
  obtain ⟨b,_,_,_,_,_,q⟩ := z
  exact ⟨b,q.adds⟩

def ready (a : Layout X) (x y : Fin n) :=
  ¬Path (ground X) x y ∨ joint X a.r x y

theorem cheap (q : Gains X Y x y) (p : planar Y) (m : ready a x y) :
    ∃ b : Layout Y, PlaneSteps a.atlas b.atlas 6 := by
  rcases m with e|e
  · exact (q.separate a p e).elim inserted.step inserted.step
  exact (q.add_across a p e).step

theorem one_budget (a : Layout X) (m : Event X Y x y) (p : planar Y)
    (h : Gains X Y x y → ready a x y) :
    ∃ b : Layout Y, ∃ k, k ≤ 6 ∧ PlaneSteps a.atlas b.atlas k := by
  cases m with
  | idle w => exact ⟨_,_,by decide,idle_step a w⟩
  | flag e t d => exact ⟨_,_,by decide,flag_step a e t d⟩
  | add q =>
    obtain ⟨u,t⟩ := cheap q p (h q)
    exact ⟨u,_,Nat.le_refl _,t⟩
  | drop q =>
    obtain ⟨v,_,_,t⟩ := q.remove a
    exact ⟨v,_,Nat.le_refl _,t.removes⟩

end Reach.Rotation
