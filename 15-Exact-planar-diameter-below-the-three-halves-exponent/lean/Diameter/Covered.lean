module

public import Diameter.TopPowers

@[expose] public section

/-!
# Summing the three bounds

This discharges the numerical cost premise of the materialized batch.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

variable {B k W n h f d L N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {g last : Layer G} {o : Origin G} {root : Patch G}
  {gs : List (Layer G)}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {bonus : Reward o.Point}

def rates (B W : Nat) : Rates :=
  ⟨B^(lastBudget+loss B W),B^middleBudget B W,B^lastBudget,B^lastBudget⟩

abbrev batchBudget := E+half-3*Q+200000

variable (b : Space B k) (weight : Power B W weightPower)
    (S : G.Sphere face n h f) (size : MapSize B n h f)
    (sep : Power B L 20) (no : root.p.holes = 0)
    (I : Index o.Point N) (cap : N ≤ 2^k)
    (chain : Chain root L (allowance h L) k (target B (firstLevel B W)) (height k) (children g)
      (levels B (firstLevel B W-low)++[B^tiny]) (gs++[last]))
    (live : 1024*((sizes B W).length*height k) < L)

include b

theorem sum_rates (e : gs.length = firstLevel B W-low) :
    Power B ((rates B W).batch gs.length) (batchBudget+loss B W) := by
  power_setup b.toBase
  have t : Power B gs.length 1 := Power.cap (by rw [e];exact Nat.le_trans (by scale_cases B W <;> decide) b.big)
  dsimp only [Rates.batch,flatFee,rates]
  unfold middleBudget
  scale_cases B W <;> closed_cost

include weight S size sep no chain live

theorem cost_rates [DecidableEq o.Point] (data : Costs o δ bonus (largeBlocks B W) ht n h)
    (full : ∀ x, root.inside x) (kept : ∀ i, root.kept i)
    (top : parents g = [root]) (num : N ≤ n) :
    CoveredCosts o face (largeBlocks B W) (singleBlocks B W)
      n h f (n+h+f+1) k (B^tiny) (portCap B L) (classes B)
      (supply I cap (largeBlocks B W) (B^tiny) last).out g gs last (rates B W) := by
  have live' : height k+(firstLevel B W-low+1)*height k ≤ L := by
    rw [sizes_length,Nat.succ_mul (firstLevel B W-low+1)] at live
    omega
  have start : target B (firstLevel B W) = target B (low+(firstLevel B W-low)) :=
    congrArg (target B) (Nat.add_sub_of_le (firstFloor B W)).symm
  have q := chain
  rw [start] at q
  obtain ⟨mid,_,fin⟩ := price_list (o:=o) b weight S size sep no (Nat.le_of_eq (Nat.add_sub_of_le (firstFloor B W))) live' q
  have info := fin.terms b size sep I cap num weight
  obtain ⟨lim,topCost⟩ := top_level b weight S size sep no I cap chain fin data full kept top info
  have counts := fin.counts b size sep
  obtain ⟨fee,initial⟩ := final_size b.toBase info counts.1 counts.2
  rw [parent_len] at initial
  exact ⟨⟨_,lim,topCost⟩,mid,⟨_,_,fin.leafLimit b S size sep no info,fee⟩,initial⟩

end Diameter.Analysis
