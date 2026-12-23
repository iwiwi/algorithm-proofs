module

public import Diameter.Covered

@[expose] public section

/-!
# The computation on a list returned by the hierarchy algorithm

A missing first or last level gives an empty result. The shape theorem
excludes these cases for the chosen list of scales.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

variable {B k W n h f L N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {o : Origin G} {root : Patch G}
  {gs : List (Layer G)} {ht : X → Nat} {δ : o.Point → o.Point → Int}

variable (b : Space B k) (weight : Power B W weightPower)
    (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
    (size : MapSize B n h f)
    (I : Index o.Point N) (cap : N ≤ 2^k) (bonus : Reward o.Point)

variable [DecidableEq o.Point] [Inhabited o.Point]

def engine (B W : Nat) (ca : Clear (largeBlocks B W) n h f k)
    (cb : Clear (singleBlocks B W) n h f k) (gs : List (Layer G)) : Meter (Records o.Point) :=
  match gs with
  | [] => ⟨[],1⟩
  | g::ls => match ls.getLast? with
    | none => ⟨[],2⟩
    | some last =>
      (batchLayers S tri ok I cap _ _ ca cb bonus (B^tiny) g ls.dropLast last).add
        (8*ls.length+25)

variable {bonus}

theorem form {z r : Nat} {rs : List Nat} (q : Chain root L (allowance h L) k h 0 [root]
    (r::(rs++[z])) gs) :
    ∃ g ms last, gs = g::(ms++[last]) ∧ parents g = [root] ∧
      Refines r L 0 (height k) g ∧
      Chain root L (allowance h L) k r (height k) (children g) (rs++[z]) (ms++[last]) := by
  generalize eg : [root] = xs at q
  cases q with
  | cons p _ div rest =>
    obtain ⟨ms,last,e⟩ := rest.shaped
    rw [Nat.zero_add,e] at rest
    exact ⟨_,ms,last,congrArg _ e,rfl,div,rest⟩

include b weight size in
theorem engine_spec (data : Costs o δ bonus (largeBlocks B W) ht n h)
    (sep : Power B L 20) (live : 1024*((sizes B W).length*height k) < L)
    (full : ∀ x, root.inside x) (kept : ∀ i, root.kept i)
    (no : root.p.holes = 0) (num : N ≤ n)
    (q : Chain root L (allowance h L) k h 0 [root] (sizes B W) gs) :
    let r := engine S tri ok I cap bonus B W (wide_clear b weight size) (thin_clear b size W) gs
    Records.Valid (score δ bonus) r.out (fun _ _ => True) ∧
      Power B r.out.length (batchBudget+loss B W) ∧ Power B r.work (batchBudget+loss B W+5) := by
  rw [sizes_eq] at q
  obtain ⟨g,ms,last,rfl,top,div,chain⟩ := form (rs:=levels B (firstLevel B W-low))
    (r:=target B (firstLevel B W)) (z:=B^tiny) q
  have len : ms.length = firstLevel B W-low := by
    have e := chain.length
    simp only [List.length_append,List.length_singleton,levels_length] at e
    omega
  have price := cost_rates b weight S size sep no I cap chain live data full kept top num
  have yes := batch_spec S tri ok I cap (wide_clear b weight size) (thin_clear b size W)
    data (singleton_costs data) (Nat.le_refl _) (Nat.le_refl (portCap B L))
    full kept top div chain price
  have upper := sum_rates b len
  simp only [engine,List.getLast?_concat,List.dropLast_concat]
  refine ⟨yes.1,upper.down yes.2.1,?_⟩
  have main := upper.down yes.2.2
  have small : Power B (ms++[last]).length 1 := Power.cap (by
    rw [List.length_append,List.length_singleton,len];exact Nat.le_trans (by scale_cases B W <;> decide) b.big)
  power_setup b.toBase
  rw [Meter.add_work]
  scale_cases B W <;> closed_cost

end Diameter.Analysis
