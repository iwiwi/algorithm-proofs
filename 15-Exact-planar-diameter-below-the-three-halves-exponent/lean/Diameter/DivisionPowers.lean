module

public import Diameter.ChildPowers

@[expose] public section

/-!
# Counts for each target size

A common factor pays for all marking and all holes at all levels.
A target size is the square of an integer power. The bound on the
number of regions uses the full credit argument of the construction.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve

def target (B i : Nat) := B^sizeExp i
def portCap (B L : Nat) := L*Layout.side (B^tiny)+1

variable {B k n h f L i d M : Nat} {X Y : Type} {G : Layout X Y}
  {root u : Patch G} {xs : List (Patch G)}
  (base : Base B k) (sep : Power B L 20)

theorem square (B i : Nat) : target B i = B^(i*Q)*B^(i*Q) := by
  rw [target,sizeExp,Nat.two_mul,Nat.pow_add]

include base

theorem side (i : Nat) : Power B (Layout.side (target B i)) (i*Q+1) := by
  have b := base.two
  have positive : 0 < target B i := Nat.pow_pos (by omega)
  have l := (Layout.side_bounds (target B i)).2.2
  rw [Nat.max_eq_right positive,square B i] at l
  rw [Power,Nat.pow_succ]
  apply Nat.le_of_not_gt
  intro small
  have bad := Nat.mul_self_lt_mul_self small
  rw [Nat.mul_mul_mul_comm] at bad
  have := Nat.mul_le_mul_left (B^(i*Q)*B^(i*Q)) (Nat.mul_self_le_mul_self b)
  rw [Nat.mul_comm _ (2*2)] at this
  rw [square B i] at bad
  exact Nat.not_le_of_lt bad (Nat.le_trans l this)

omit base in
theorem square_lower (i : Nat) : B^(i*Q) ≤ Layout.side (target B i) := by
  have e := (Layout.side_bounds (target B i)).2.1
  apply Nat.le_of_not_gt
  intro bad
  exact Nat.not_le_of_lt (Nat.mul_self_lt_mul_self bad) (by rwa [←square])

include sep

theorem port_bound : Power B (portCap B L) (7*Q+5000) := by
  power_setup base
  have x : Power B (Layout.side (B^tiny)) (7*Q+1) := side base 7
  unfold portCap
  closed_cost

theorem region_size (lo : 7 ≤ i) (hi : i ≤ high+2) (e : Power B d 100)
    (a : Ready (target B i) L u) (holes : u.p.holes ≤ d) :
    PatchSize B (sideExp i) u := by
  power_setup base
  have := side base i
  have y : Power B (L*Layout.side (target B i)) (sideExp i) := by
    unfold sideExp
    rank_cost
  refine ⟨?_,y.down a.2,e.down holes,?_,?_⟩
  · exact ((Power.exactPow (B:=B) (a:=sizeExp i)).lift base.two
      (by unfold sizeExp sideExp;omega)).down a.1
  · simp only [Q,sideExp]
    omega
  simp only [sideExp,half,Q,high] at hi ⊢
  omega

theorem in_level (lo : 7 ≤ i) (hi : i ≤ high+2) (e : Power B d 100)
    (a : Budget root (target B i) L d M k xs) (no : root.p.holes = 0)
    (p : u ∈ xs) : PatchSize B (sideExp i) u := by
  obtain ⟨q,m⟩ := a.pieces _ p
  rw [no,Nat.zero_add] at m
  exact region_size base sep lo hi e q m

theorem pieces (size : MapSize B n h f) (e : Power B d 100)
    (a : Budget root (target B i) L d (allowance h L) k xs) :
    Power B xs.length (pieceExp i) := by
  power_setup base
  have := size.darts
  have w : Power B ((d+1)*allowance h L) (E+3000) := by
    unfold allowance
    closed_cost
  have p := w.factor (d:=sizeExp i) base.two a.length
  exact p.lift base.two (by unfold pieceExp;omega)

end Diameter.Analysis
