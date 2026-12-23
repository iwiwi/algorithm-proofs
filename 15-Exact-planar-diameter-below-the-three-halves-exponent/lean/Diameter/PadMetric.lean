module

public import Diameter.PadArc

@[expose] public section

/-!
# Faithful padding and depth control
-/

namespace Diameter

open Planar.QCircuit Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F}

theorem reachable (S : A.Valid face) (w : D → Int) : Reaches (network A w) := by
  intro x y
  let P z := ∃ c, Walk (network A w) x z c
  have step (d) : P (A.vertex d) → P (A.End d) := by
    rintro ⟨c,q⟩
    exact ⟨_,q.append (.one ⟨A.rev d,by rw [Layout.End,S.dual],rfl,rfl⟩)⟩
  exact S.link P step _ _ ⟨0,.nil _⟩

namespace Padding.Boundary

open CycleRanks

variable {h : Nat}
  (C : Chart A.next face h) (pre : Place C → Place C)
  (q : (bands C pre).Sound A) (S : A.Valid face) (u : A.Loopless)
  (W : Nat) (w : D → Int) (lo : ∀ d, 0 ≤ w d) (weight : ∀ d, w d ≤ (W : Int))

include weight

theorem sides (y : Inc C) :
    Safe C w W ((map C pre q S u).vertex y) ((map C pre q S u).End y) := by
  change Safe C w W _ (Bands.head A (bands C pre) (Bands.pair A (bands C pre) y))
  rw [q.endpoints S]
  exact all_sides C S weight pre y

theorem graded : Graded (origin C pre q S u W w lo) W (ht C) := by
  refine ⟨?_,fun y => (sides C pre q S u W w weight y).2.1,?_,?_⟩
  · rintro (x|y) e
    · rfl
    contradiction
  · intro y p
    obtain ⟨d,m⟩ := Option.isSome_iff_exists.mp p
    obtain rfl := (old_iff ..).mp m
    exact weight _
  intro y
  change price C pre w W y ≤ (unitCost C (Bands.head A (bands C pre) y)
    (Bands.head A (bands C pre) (Bands.pair A (bands C pre) y))*W : Nat)
  rw [q.endpoints S,price]
  split
  next d _ =>
    refine Int.le_trans (weight d) (Int.ofNat_le.mpr ?_)
    exact Nat.le_mul_of_pos_left _ (by unfold unitCost; omega)
  exact Int.le_refl _

theorem simulate : Simulates (network A w)
    (network (map C pre q S u) (origin C pre q S u W w lo).w) (rep C) := by
  rintro _ _ _ ⟨y,rfl,rfl,rfl⟩
  cases e : oldArc C y with
  | some d =>
    obtain rfl := (old_iff ..).mp e
    exact ⟨w d,.one ⟨d,rfl,rfl,rfl⟩,Int.le_refl _⟩
  | none =>
    change ∃ c, Walk _ _ _ c ∧ c ≤ price C pre w W y
    rw [price,e]
    have p := (all_sides C S weight pre y).2.2.2
    change ∃ c, Walk _ (rep C (Bands.head A (bands C pre)
      (Bands.pair A (bands C pre) y))) _ c ∧ _
    rw [q.endpoints S]
    exact p

theorem faithful : (origin C pre q S u W w lo).Exact := by
  intro x y d wlk
  obtain ⟨c,v,p⟩ := wlk.project (simulate C pre q S u W w lo weight)
  have z := preserves C pre q S u W w lo
  have t := (z.walks (project C pre q S u W w lo x)
    (project C pre q S u W w lo y) _).mp v
  rw [z.right,z.right] at t
  exact ⟨c,t,p⟩

end Padding.Boundary
end Diameter
