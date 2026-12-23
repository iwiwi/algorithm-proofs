module

public import Diameter.Children
public import Diameter.Growth

@[expose] public section

namespace Diameter.Carve

open Growth Planar.QCircuit Planar.QPiece Planar.QFace Decor

variable {n h f k : Nat}

theorem grid_linear (pos : 0 < h) (v : n ≤ h) :
    gridCost n h k ≤ base k ^ 24 * h := by
  simp only [gridCost,Enumeration.imageCost,Enumeration.fee,OrbitArray.roundsCost]
  apply expand
  · linear_count
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem search_linear {H : Nat} (pos : 0 < H) (r : h ≤ H) (v : n ≤ H) (t : f ≤ H) :
    Separator.cost n h f k ≤ base k ^ 48 * H := by
  simp only [Separator.cost,Separator.breadthCost,Separator.tourFee,Separator.sampleFee,
    Separator.maskCost,Cofacial.limit,Cofacial.price,Cofacial.fee,
    Multiple.size,Multiple.cost,Multiple.queryFee,Multiple.fee,
    Multiple.searchFee,Sort.budget,Separator.shortenCost,Separator.pivotFee,Separator.testFee,
    Separator.clusterFee,Separator.pairFee,Separator.classifyFee,Separator.trimCost,
    Separator.fillCost,Buckets.fee,Components.price,Components.charge,Seeded.fee]
  apply expand
  · linear_count
  decide

end Diameter.Carve

namespace Diameter.Carve

open Growth Planar.QCircuit Planar.QPiece Planar.QFace Decor

variable {n h f k : Nat} {X Y : Type} {G : Layout X Y}
  {u : Patch G} {b : Bool} {c : Choice u.p b} {i : Bool}

theorem positive (u : Patch G) : 0 < u.p.h :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (u.p.G.darts.key u.s.start).isLt

theorem bound_rounds (cap : h < 2^k) (pos : 0 < k) : rounds h ≤ k := by
  by_cases zero : h = 0
  · rwa [zero,rounds,Nat.log2_zero]
  apply Classical.byContradiction
  intro bad
  have b : k ≤ h.log2 := by unfold rounds at bad; omega
  have := Nat.le_trans (Nat.pow_le_pow_right (show 0 < 2 by decide) b)
    (Nat.log2_self_le zero)
  omega

theorem package_cost (cap : 7*u.p.h+2 < 2^k) :
    cost u.p c i k ≤ base k ^ 32 * u.p.h := by
  let h := (c.split.piece i).h
  have pos := positive u
  have t : Linear k u.p.h (gridCost u.p.n u.p.h k) 24 := grid_linear pos u.p.vertices
  have m : h ≤ u.p.h := c.split.monotone i
  have rounds_ok := bound_rounds (h:=h) (k:=k) (by omega) (by
    cases k <;> simp at * <;> omega)
  have rk : Scalar k (rounds h) 1 := Nat.le_trans rounds_ok Scalar.self
  change gridCost u.p.n u.p.h k+2+Assemble.cost h k ≤ _
  simp only [Assemble.cost,OrbitArray.nameCost,OrbitArray.roundsCost,Enumeration.fee]
  apply expand
  · linear_count
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem choose_linear (u : Patch G) (k : Nat) :
    chooseCost u.p k ≤ base k ^ 60 * u.p.h := by
  have pos := positive u
  have v := u.p.faces
  have bi : capN u.p ≤ 3*u.p.h ∧ capH u.p ≤ 3*u.p.h ∧ capF u.p ≤ 3*u.p.h := by
    unfold capN capH capF Piece.holes
    have := u.p.vertices
    have := u.p.mark_bound
    have := u.p.G.faces.bound u.p.region.hole
    have := u.p.G.faces.bound (Layout.Neg u.p.region.hole)
    omega
  have fc : Linear k u.p.h (capF u.p) 1 :=
    Nat.le_trans bi.2.2 (Nat.mul_le_mul_right _ (Scalar.lit (k:=k) (by decide : 3 ≤ 1024)))
  have z : Linear k u.p.h
      (Separator.cost (capN u.p) (capH u.p) (capF u.p) k) 49 := by
    have a : Linear k u.p.h (3*u.p.h) (1+0) :=
      Linear.times (Scalar.lit (by decide)) (Linear.top (Nat.le_refl _))
    exact Nat.le_trans (search_linear (H:=3*u.p.h) (by omega) bi.2.1 bi.1 bi.2.2)
      (show Linear k u.p.h (base k ^ 48 * (3*u.p.h)) (48+(1+0)) from
        Linear.times (show Scalar k (base k ^ 48) 48 from Nat.le_refl _) a)
  simp only [chooseCost,cutCost,Enumeration.fee,Buckets.fee]
  apply expand
  · linear_count
  decide

end Diameter.Carve
