module

public import Sorting.Pooling.Step

@[expose] public section

/-!
# A bound for a whole adaptive pass including the cap on each final tag
-/

namespace Sorting.Pooling.Process
open Finset

noncomputable section


open scoped Classical

variable {I A D Ω Q : Type} {g : I → Ω → ℝ} {f : Ω → Q → Bool} {P : Ω → Prop}
  {s : StateOf I D} {a : Lot I A} {d : ℕ} [Fintype A] [Fintype D]
  {r : Process A D} {stop : Finset I → Finset I → Prop}

def initial (a : Lot I A) (t : D) : StateOf I D := ⟨⟨a.z,∅,fun _ => t,a.v⟩,a.u⟩

theorem begin_valid {ω : Ω} (_ha : r.Fits a) (hp : Proper r.B g ω a.z) (t : D) :
    r.Valid a g ω (initial a t) := by
  exact ⟨hp,⟨empty_subset _,Subset.rfl,disjoint_empty_left _,fun _ _ => rfl,fun _ _ _ => rfl⟩,
    fun _ hi => ((notMem_empty _) hi).elim,Subset.rfl,disjoint_empty_right _,fun _ _ => rfl⟩

def rate (r : Process A D) := r.error+r.price*r.group/r.scale
def sideCost (r : Process A D) := r.price * (Fintype.card D*(r.scale/2) + Fintype.card D)

variable [Fintype I]

def Done (r : Process A D) (a : Lot I A) (g : I → Ω → ℝ)
    (stop : Finset I → Finset I → Prop) (ω : Ω) (y : Lot I D) (d : ℕ) :=
  Proper r.B g ω y.z ∧ a.Retained y ∧ y.has r.post ∧ y.counts ≤ r.aim ∧
  ∃ u ⊆ a.u, stop u y.v ∧
    (d:ℝ)+total r.B y.z + r.price*loss (r.aim-y.counts) +
        r.extra*((a.v.card:ℝ)-y.v.card) ≤
      total r.B a.z + r.price*loss (r.plan-a.counts) +
        r.rate*a.u.card + r.sideCost + r.price*u.card

theorem trim_end {ω : Ω} (hs : r.Valid a g ω s) (hd : stop s.left s.v)
    (hc : (d:ℝ)+(total r.B s.z-r.extra*s.v.card)+r.price*loss (r.aim-s.toLot.counts) ≤
      total r.B a.z-r.extra*a.v.card+r.rate*a.u.card+
      r.price*(0+loss (r.plan-a.counts)+s.left.card+Fintype.card D*(r.scale/2))) :
    ∃ y : Lot I D, r.Done a g stop ω y d ∧
      ∀ ω', r.Valid a g ω' s → r.Done a g stop ω' y d := by
  obtain ⟨u,hu,he,hl⟩ := tally_trim r.nn s.f s.u
  let y : Lot I D := ⟨s.z,u,s.f,s.v⟩
  have hy (ω') (hω : r.Valid a g ω' s) : r.Done a g stop ω' y d := by
    obtain ⟨hp,⟨h₁,h₂,h₃,h₄,h₅⟩,hh,h₆,_⟩ := hω
    refine ⟨hp,⟨hu.trans h₁,h₂,disjoint_of_subset_left hu h₃,h₄,h₅⟩,
      fun i hi => hh i (hu hi),he,s.left,h₆,hd,?_⟩
    dsimp only [y,Lot.counts,sideCost]
    unfold Lot.counts at hc
    linarith only [hc,mul_le_mul_of_nonneg_left hl r.pp]
  exact ⟨y,hy _ hs,hy⟩

omit [Fintype I] in
theorem no_loss {x y : D → ℝ} (h : x ≤ y) : loss (x-y) ≤ 0 := by
  exact sum_nonpos (fun i _ => max_le le_rfl (sub_nonpos.mpr (h i)))

variable [DecidableEq I]

theorem run (ha : r.Fits a) (hw : r.Rules a f P g stop) (t : D)
    (hp : ∀ ω, P ω → Proper r.B g ω a.z) :
    Game f P (r.Done a g stop) := by
  have hg := (r.stream a g stop).transfer (s := initial a t)
    (works ha hw) (fun ω h => begin_valid ha (hp ω h) t)
    (tally_empty _) (no_loss r.covers)
  apply hg.bind
  intro s d
  by_cases hh : ∃ ω, P ω ∧ r.Valid a g ω s
  · by_cases ht : stop s.left s.v ∧
        (d:ℝ)+(total r.B s.z-r.extra*s.v.card)+r.price*loss (r.aim-s.toLot.counts) ≤
          total r.B a.z-r.extra*a.v.card+r.rate*a.u.card+
          r.price*(0+loss (r.plan-a.counts)+s.left.card+Fintype.card D*(r.scale/2))
    · obtain ⟨ω,_,hs⟩ := hh
      obtain ⟨y,_,hy⟩ := trim_end hs ht.1 ht.2
      exact Game.done y fun ω h => (by rw [add_zero];exact hy _ h.2.1)
    · apply Game.done (initial a t).toLot
      intro ω h
      have he := h.2.2.2
      rw [mass_eq,mass_eq] at he
      exact (ht ⟨h.2.2.1,he⟩).elim
  · exact Game.done (initial a t).toLot fun ω h => (hh ⟨ω,h.1,h.2.1⟩).elim

end
end Sorting.Pooling.Process
