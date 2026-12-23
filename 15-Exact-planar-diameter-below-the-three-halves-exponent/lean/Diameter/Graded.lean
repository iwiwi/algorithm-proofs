module

public import Diameter.PadBuild

@[expose] public section

/-!
# Short segments starting at height zero
-/

namespace Diameter

open Planar.QCircuit Planar.QFace Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {W : Nat}
  {w : D → Int} {level : V → Nat} {a b : D}

structure Slope (A : Layout V D) (w : D → Int) (level : V → Nat) (W : Nat) : Prop where
  rise : ∀ y, level (A.End y) ≤ level (A.vertex y)+1
  cost : ∀ y, w y ≤ (3*(level (A.vertex y)+level (A.End y)+1)*W : Nat)

namespace Slope

variable (ok : A.Valid face) (p : Slope A w level W)
include ok p

theorem arc (y : D) :
    Near (network A w) W (A.vertex y) (A.End y) (6*(level (A.vertex y)+1)) := by
  have e := p.cost y
  have f := p.cost (A.rev y)
  have c : A.End (A.rev y) = A.vertex y := by rw [Layout.End,ok.dual]
  rw [c] at f
  have b := p.rise y
  change w (A.rev y) ≤ (3*(level (A.End y)+level (A.vertex y)+1)*W : Nat) at f
  refine ⟨⟨_,.one ⟨A.rev y,c,rfl,rfl⟩,Int.le_trans f ?_⟩,⟨_,.one ⟨y,rfl,rfl,rfl⟩,
    Int.le_trans e ?_⟩⟩ <;> exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (by omega))

theorem segment (z : level (A.vertex a) = 0) (i : Nat) :
    level (A.vertex (visit A.next a i)) ≤ i ∧
    Near (network A w) W (A.vertex a) (A.vertex (visit A.next a i)) (6*i*i) := by
  induction i with
  | zero => exact ⟨Nat.le_of_eq z,Near.zero ..⟩
  | succ i ih =>
    rw [visit,Layout.next_vertex ok]
    have e := p.rise (visit A.next a i)
    have m := (ih.2.add (p.arc ok (visit A.next a i)))
    refine ⟨Nat.le_trans e (Nat.succ_le_succ ih.1),m.more ?_⟩
    rw [Nat.mul_succ 6 i,Nat.mul_succ (6*i+6),Nat.add_mul]
    have := ih.1
    omega

theorem interval {m : Nat} (L : A.Listing face m) {i j : Nat}
    (p1 : i < m) (p2 : j < m) (z : level (L.point i) = 0)
    (g : L.number i ≤ L.number j) :
    let d := L.number j - L.number i
    Near (network A w) W (L.point i) (L.point j) (6*d*d) := by
  have h := (p.segment ok z (L.number j-L.number i)).2
  have q : visit A.next (L.atD i) (L.number j-L.number i) = L.atD j := by
    rw [←L.place ok p1,Layout.Listing.dart,←plus,Nat.add_sub_of_le g]
    exact L.place ok p2
  rw [q] at h
  exact h

end Slope
end Diameter
