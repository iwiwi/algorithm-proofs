module

public import Diameter.AddressPower

@[expose] public section

/-!
# Concrete block settings

The two calls use the same price bounds. The input parameter W is a
bound on genuine arc costs. Auxiliary arc costs use a larger bound P.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

def switch (B W x y z : Nat) :=
  if W ≤ B^shortPower then x else if W ≤ B^mediumPower then y else z

def largeBlocks (B W : Nat) : Sizes :=
  ⟨switch B W (B^(7*Q)) (B^(5*Q)) (B^(3*Q)),switch B W (B^(148*Q)) (B^(150*Q)) (B^(152*Q)),
    switch B W (B^(73*Q+Q/2)) (B^(71*Q+Q/2)) (B^(69*Q+Q/2)),
    switch B W (B^(81*Q+3*Q/4)) (B^(83*Q+3*Q/4)) (B^(85*Q+3*Q/4)),
    switch B W (B^(15*Q+Q/2)) (B^(17*Q+Q/2)) (B^(19*Q+Q/2)),
    B^(4720*Q),B^(4*E),B^(2*E),W⟩

def singleBlocks (B W : Nat) : Sizes := ⟨1,1,1,1,1,1,B^(4*E),B^(2*E),W⟩

def classes (B : Nat) := B^(1680*Q+6000)

variable {B k W n h f : Nat} {X Y : Type} {G : Layout X Y}
  {o : Origin G} {δ : o.Point → o.Point → Int} {bonus : Reward o.Point}
  {ht : X → Nat} {u : Patch G} (b : Space B k) (weight : Power B W weightPower)
  (size : MapSize B n h f)

theorem smallBlocks (B W) : Narrow (singleBlocks B W) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem singleton_costs (data : Costs o δ bonus (largeBlocks B W) ht n h) :
    Costs o δ bonus (singleBlocks B W) ht n h :=
  ⟨data.metric,data.grade,data.faith,data.pos,data.bound,data.offset,data.high,data.price⟩

include weight

theorem bigBlocks : Wide B (largeBlocks B W) :=
  by
    refine ⟨?_,?_,?_,?_,?_,weight,Power.exactPow⟩
    all_goals
      by_cases p : W ≤ B^shortPower <;> by_cases q : W ≤ B^mediumPower <;>
        simp only [largeBlocks,switch,loss,jump,p,q,↓reduceIte] <;> rfl

theorem magLarge : Magnitudes B (largeBlocks B W) := ⟨weight,Power.exactPow,Power.exactPow⟩
theorem magSmall : Magnitudes B (singleBlocks B W) := ⟨weight,Power.exactPow,Power.exactPow⟩

include b

theorem large_tuning : Tuning (largeBlocks B W) B := by
  have h : 0 < B := Nat.lt_of_lt_of_le (by decide) b.two
  have z := bigBlocks weight
  have s : 148*Q+2*loss B (largeBlocks B W).W ≤ 152*Q := by
    change 148*Q+2*loss B W ≤ _
    scale_cases B W <;> decide
  refine ⟨?_,?_,?_,?_,?_,(z.bands b.toBase).lift b.two s,z.names b.toBase,?_,
    magLarge weight⟩
  · rw [z.micro];exact Nat.pow_pos h
  · rw [z.steps];exact Nat.pow_pos h
  · rw [z.micro,z.span]
    apply Nat.pow_le_pow_right h
    change 7*Q-2*loss B W ≤ 73*Q+Q/2-2*loss B W
    scale_cases B W <;> decide
  · rw [z.barrier];exact Nat.pow_pos h
  · rw [z.inner];exact Nat.pow_pos h
  rw [z.steps]
  exact Nat.pow_le_pow_right h s

theorem small_tuning (g : Layer G) : Tuning (SizesAt (singleBlocks B W) g) B := by
  have a : Narrow (SizesAt (singleBlocks B W) g) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have hi : Power B 1 1 := Power.cap (Nat.le_trans (by decide) b.two)
  refine ⟨by exact Nat.zero_lt_one,by exact Nat.zero_lt_one,Nat.le_refl _,Nat.zero_lt_one,Nat.zero_lt_one,?_,?_,
    hi.lift b.two (by decide),⟨weight,Power.exactPow,Power.exactPow⟩⟩
  · rw [a.bands];exact hi.lift b.two (by decide)
  rw [a.names];exact hi.lift b.two (by decide)

include size

theorem wide_clear : Clear (largeBlocks B W) n h f k :=
  b.layout size (large_tuning b weight).names

omit weight in
theorem thin_clear (W : Nat) : Clear (singleBlocks B W) n h f k := by
  refine b.layout size ?_
  rw [(smallBlocks B W).names]
  exact (Power.cap (Nat.le_trans (by decide : 1 ≤ 2) b.two)).lift b.two (by decide)

theorem wide_fits {N : Nat} (hi : N ≤ h) :
    Fits (largeBlocks B W) k h N (classes B) := by
  have hp := Nat.lt_of_lt_of_le (by decide : 0 < 2) b.two
  refine b.legal size (large_tuning b weight) (Nat.pow_pos hp) hi ?_
  change N ≤ B^(1680*Q+6000)*B^(4720*Q)
  rw [←Nat.pow_add]
  exact ((size.darts.down hi).lift b.two (by decide)).out

theorem thin_fits {g : Layer G} {w : Group G} (p : w ∈ g) (hi : w.parent.p.h ≤ h) :
    Fits (SizesAt (singleBlocks B W) g) k h w.parent.p.h 1 := by
  refine b.legal size (small_tuning b weight g) (Nat.succ_pos _) hi ?_
  rw [Nat.one_mul]
  exact Nat.le_succ_of_le (le_maxSize p)

end Diameter.Analysis
