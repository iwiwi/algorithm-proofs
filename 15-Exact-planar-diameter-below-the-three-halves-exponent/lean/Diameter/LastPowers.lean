module

public import Diameter.ScaleList

@[expose] public section

/-!
# Both uses of the final partition

The table family is constructed at the top and locally at the leaves.
The profile bound for a local source is charged on the second use.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

variable {B k W n h f d L N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {last : Layer G} {o : Origin G} {root : Patch G}

variable (b : Space B k) (weight : Power B W weightPower)
    (S : G.Sphere face n h f) (size : MapSize B n h f)
    (sep : Power B L 20)
    (no : root.p.holes = 0) (e : LastStep root last B L h k d)

namespace LastStep

include b size sep e

theorem counts : Power B (parents last).length (pieceExp low) ∧
    Power B (children last).length (pieceExp 7) := by
  have y := sep.lift (d:=100) b.two (by decide)
  exact ⟨pieces b.toBase sep size (y.down (Nat.le_trans (Nat.le_add_right ..) e.upto)) e.before,
    pieces b.toBase sep size (y.down e.upto) e.after⟩

include no

omit size in
theorem parent {w : Group G} (m : w ∈ last) :
    PatchSize B (sideExp low) w.parent :=
  in_level b.toBase sep (by decide) (by decide)
    ((sep.lift b.two (by decide)).down (Nat.le_trans (Nat.le_add_right ..) e.upto))
    e.before no (List.mem_map.mpr ⟨w,m,rfl⟩)

include S in
theorem leafLimit {y : Supply o.Point k} (info : TermSize B W (B^tiny) (portCap B L) y) :
    LeafLimits last o face n h f k y.v (n+h+f+1) (B^tiny) (portCap B L)
      y.R (B^parentBudget) (B^leafBudget) := by
  intro w m
  exact ⟨b.compact size (dart_bound _ S.darts),
    fun q => leaf_cost b.toBase S size info q (e.parent b sep no m)⟩

omit no in
theorem terms [DecidableEq o.Point] (I : Index o.Point N) (cap : N ≤ 2^k)
    (num : N ≤ n) (weight : Power B W weightPower) :
    TermSize B W (B^tiny) (portCap B L) (supply I cap (largeBlocks B W) (B^tiny) last).out := by
  have num' := (size.vertices.down num).lift (d:=E+5000) b.two (by decide)
  refine ⟨num',?_,Power.exactPow,port_bound b.toBase sep,?_⟩
  · change Power B (Tiny.pack o (children last) k).out.length _
    rw [Tiny.pack,Wide.size]
    exact (e.counts b size sep).2
  change Power B (Tiny.radius (B^tiny) W) _
  power_setup b.toBase
  unfold Tiny.radius
  by_cases w : W ≤ B^shortPower
  · have good : Power B W shortPower := w
    simp only [radiusPower,loss,jump,ite_eq_left w]
    closed_cost
  by_cases v : W ≤ B^mediumPower
  · have good : Power B W mediumPower := v
    simp only [radiusPower,loss,jump,ite_eq_right w,ite_eq_left v]
    closed_cost
  simp only [radiusPower,loss,jump,ite_eq_right w,ite_eq_right v]
  closed_cost

end LastStep
end Diameter.Analysis
