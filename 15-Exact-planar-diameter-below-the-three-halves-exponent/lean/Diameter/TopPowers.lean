module

public import Diameter.LastPowers

@[expose] public section

/-!
# The first level

Every port in a top-level query is a marked original vertex. Its
membership in the final family follows from the same refinement chain.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

variable {B k W n h f d L N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {g last : Layer G} {o : Origin G} {root : Patch G}
  {gs : List (Layer G)} {rs : List Nat}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {bonus : Reward o.Point}

variable (b : Space B k) (weight : Power B W weightPower)
    (S : G.Sphere face n h f) (size : MapSize B n h f)
    (sep : Power B L 20) (no : root.p.holes = 0)
    (I : Index o.Point N) (cap : N ≤ 2^k)
    (chain : Chain root L (allowance h L) k (target B (firstLevel B W)) (height k)
      (children g) (rs++[B^tiny]) (gs++[last]))
    (e : LastStep root last B L h k d)

include b weight S size sep no chain e

set_option maxRecDepth 4096 in
theorem top_level [DecidableEq o.Point]
    (data : Costs o δ bonus (largeBlocks B W) ht n h)
    (full : ∀ x, root.inside x) (kept : ∀ i, root.kept i)
    (top : parents g = [root])
    (info : TermSize B W (B^tiny) (portCap B L) (supply I cap (largeBlocks B W) (B^tiny) last).out) :
    OuterLimits g face n h f (n+h+f+1) (B^tiny) (portCap B L) (classes B)
      (B^(E+half-11*Q+3*loss B W+60000)) (largeBlocks B W) (some (supply I cap (largeBlocks B W) (B^tiny) last).out) ∧
    Power B (outerFee (B^(E+half-11*Q+3*loss B W+60000)) (parents g).length (children g).length) (lastBudget+loss B W) := by
  have depth : Power B (height k) 100 := by
    power_setup b.toBase
    unfold height Carve.block
    closed_cost
  power_setup b.toBase
  constructor
  · intro w m
    refine ⟨wide_fits b weight size (dart_bound _ S.darts),?_⟩
    intro u p
    have a : u ∈ children g := List.mem_flatMap.mpr ⟨_,m,p⟩
    have small := in_level b.toBase sep (Nat.le_trans (by decide) (firstFloor B W))
      (firstBound B W) depth chain.head no a
    have eq : sideExp (firstLevel B W) = half-4*Q+loss B W+5000 := by
      scale_cases B W <;> rfl
    rw [eq] at small
    have upper : h+h < 2^k := by
      have := size.darts
      apply b.fits (i:=2*E) _ (by decide)
      closed_cost
    have tinySize (u) (m : u ∈ children last) :
        u.p.h ≤ B^tiny ∧ u.p.marks+1 ≤ portCap B L :=
      ⟨(e.after.pieces u m).1.1,Nat.add_le_add_right (e.after.pieces u m).1.2 _⟩
    refine ⟨⟨⟨Tiny.world S data.faith upper full kept chain.final,
      Tiny.size_all S upper data.grade tinySize,b.geom info (magLarge weight).range⟩,?_⟩,?_⟩
    · intro x mark
      exact Tiny.boundary_included (chain.remaining a mark)
    have call := (bigBlocks weight).child (u:=u) (v:=w.parent)
      (y:=(supply I cap (largeBlocks B W) (B^tiny) last).out)
      (A:=classes B) (z:=B^tiny) (t:=portCap B L) b.toBase S size (magLarge weight)
    rw [show (largeBlocks B W).W = W by rfl] at call
    exact call small info Power.exactPow
  have := pieces b.toBase sep size depth chain.head
  rw [top,List.length_singleton]
  unfold outerFee gatherFee
  unfold pieceExp sizeExp at this
  scale_cases B W <;> closed_cost

end Diameter.Analysis
