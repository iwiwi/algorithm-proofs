module

public import Diameter.PadPower

@[expose] public section

/-!
# Returning the answers to the original vertex set

All functions used to index preserved vertices are the explicit
bijections constructed with the padded map.
-/

namespace Diameter.Analysis

open Planar.QCircuit Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {W n h f B k : Nat} {δ : V → V → Int}
  (p : Padded A w W) (I : Index V n) (bonus : Reward V)
  (env : Environment B k W p.n p.h p.f n)

def readBack (d : D) : Meter (V → Int) :=
  let J := genuineIndex p I
  letI := Enumeration.equal J
  letI : Inhabited p.o.Point := ⟨p.lift (A.vertex d)⟩
  let a := solver p.S p.tri p.ok p.d J (bonus.along p.back) B k W env
  ⟨a.out ∘ p.lift,a.work+4⟩

variable (d : D)

theorem readBack_spec (metric : Realizes (network A w) δ)
    (pos : ∀ d, 0 ≤ w d) (small : bonus.Bounds (B^(4*E)))
    (large : B^E ≤ p.h) :
    let z := readBack p I bonus env d
    (∀ x Z, Z ≤ z.out x ↔ ∃ y, Z ≤ (bonus.fromSource x).value y (δ x y)) ∧
      Power B z.work (solverBudget+loss B W+5) := by
  let J := genuineIndex p I
  letI := Enumeration.equal J
  letI : Inhabited p.o.Point := ⟨p.lift (A.vertex d)⟩
  obtain ⟨a,b⟩ := solver_spec p.S p.tri p.ok p.d J env large
    (supplied p d env I metric pos bonus small)
  refine ⟨?_,?_⟩
  · intro x Z
    refine (a (p.lift x) Z).trans ?_
    simp only [score,genuineMetric,p.keep.left,Reward.fromSource,Reward.atLabel,Reward.value,Reward.gain,
      Reward.plain,Reward.discount,Reward.along,Function.comp_apply]
    constructor
    · rintro ⟨y,h⟩
      exact ⟨_,h⟩
    rintro ⟨y,h⟩
    exact ⟨p.lift y,by rwa [p.keep.left]⟩
  exact (b.add (Power.cap (Nat.le_trans (by decide) env.space.big)) env.space.two).lift
    env.space.two (by scale_cases B W <;> decide)

variable (S : A.Sphere face n h f) (ok : A.Loopless)
  (pos : ∀ d, 0 ≤ w d) (hi : ∀ d, w d ≤ (W : Int)) (e : Original B k W n h)

def solveOriginal : Meter (V → Int) :=
  let lo := pos
  let z := Padded.make S ok d lo hi (e.pad S)
  let env := (e.padding S ok d lo hi).1
  (readBack z.out S.vertices bonus env d).add (z.work+10)

theorem solveOriginal_spec (metric : Realizes (network A w) δ)
    (small : bonus.Bounds (B^(4*E))) :
    let z := solveOriginal bonus d S ok pos hi e
    (∀ x Z, Z ≤ z.out x ↔ ∃ y, Z ≤ (bonus.fromSource x).value y (δ x y)) ∧
      Power B z.work (solverBudget+loss B W+20) := by
  let lo := pos
  let z := Padded.make S ok d lo hi (e.pad S)
  obtain ⟨env,large,charge⟩ := e.padding S ok d lo hi
  obtain ⟨a,b⟩ := readBack_spec z.out S.vertices bonus env d metric pos small large
  refine ⟨a,?_⟩
  change Power B (z.work+10+(readBack z.out S.vertices bonus env d).work) _
  power_setup e.space.toBase
  scale_cases B W <;> closed_cost

end Diameter.Analysis
