module

public import Diameter.Tuning

@[expose] public section

/-!
# All children of an intermediate division
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

variable {B k W n h f i d L : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {g : Layer G} {o : Origin G} {root : Patch G}

abbrev middleBudget (B W : Nat) := E+half-3*Q+loss B W+100000

theorem parent_exponent (i : Nat) : sizeExp (i+1) ≤ 2*sideExp i+2*Q := by
  rw [sizeExp,sideExp,Nat.succ_mul i Q]
  omega

theorem layer_exponents (i : Nat) (hi : i < firstLevel B W) :
    pieceExp (i+1) ≤ E+5000 ∧ childExp B W i+pieceExp i+100 ≤ middleBudget B W := by
  unfold childExp middleBudget
  scale_cases B W <;> simp only [high,pieceExp,sizeExp,half,E,Q] at hi ⊢ <;> omega

variable (b : Space B k) (weight : Power B W weightPower)
    (S : G.Sphere face n h f) (size : MapSize B n h f)
    (sep : Power B L 20) (lo : low ≤ i) (hi : i < firstLevel B W)

include b hi in
theorem middle_total (p : Power B (parents g).length (pieceExp (i+1)))
    (q : Power B (children g).length (pieceExp i)) :
    Power B (5*(parents g).length+3+
      outerFee (B^childExp B W i) (parents g).length (children g).length) (middleBudget B W) := by
  power_setup b.toBase
  obtain ⟨l,r⟩ := layer_exponents i hi
  have s : pieceExp i ≤ E+5000 := Nat.add_le_add_right (Nat.sub_le ..) _
  have h₁ : E+5000+100 ≤ middleBudget B W := by unfold middleBudget;scale_cases B W <;> decide
  unfold outerFee gatherFee
  variable_cost

include b weight S size sep lo hi

theorem intermediate (no : root.p.holes = 0)
    (before : Power B d 100) (after : Power B (d+height k) 100)
    (p : Budget root (target B (i+1)) L d (allowance h L) k (parents g))
    (div : Refines (target B i) L d (height k) g)
    (q : Budget root (target B i) L (d+height k) (allowance h L) k (children g)) :
    Priced o face (singleBlocks B W) n h f (n+h+f+1) k (B^middleBudget B W) g := by
  have nums := pieces b.toBase sep size before p
  have nums' := pieces b.toBase sep size after q
  refine ⟨_,_,_,_,div,?_,middle_total b hi nums nums'⟩
  have parent (w : Group G) (m : w ∈ g) : Power B w.parent.p.h (2*sideExp i+2*Q) :=
    ((Power.exactPow (B:=B) (a:=sizeExp (i+1))).lift b.two (parent_exponent i)).down
      (p.pieces _ (List.mem_map.mpr ⟨_,m,rfl⟩)).1.1
  have bound : Power B (maxSize g) (2*sideExp i+2*Q) :=
    maxSize_le (fun w m => (parent w m).out)
  let a := SizesAt (singleBlocks B W) g
  have cutoff : Power B a.D (2*sideExp i+2*Q+1) := by
    change Power B (maxSize g+1) _
    power_setup b.toBase
    variable_cost
  have sys : Narrow a := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have mag : Magnitudes B a := ⟨weight,Power.exactPow,Power.exactPow⟩
  intro w m
  refine ⟨thin_fits b weight size m (dart_bound _ S.darts),?_⟩
  intro u h
  have present : u ∈ children g := List.mem_flatMap.mpr ⟨w,m,h⟩
  have r := in_level b.toBase sep (Nat.le_trans (by decide) lo)
    (Nat.le_trans (Nat.le_of_lt hi) (firstBound B W)) after q no present
  exact ⟨⟨sys.width,b.compact size (dart_bound u S.darts)⟩,
    sys.child b.toBase S size mag lo hi r (parent w m) cutoff⟩

end Diameter.Analysis
