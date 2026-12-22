module
public import Planar.SDrain

@[expose] public section

namespace Planar.SCPU
open QCircuit QPiece
variable {D E : Nat}

def nominal (n : Nat) : Nat := 2^(n.log2/23)

theorem nominal_pos (n) : 0 < nominal n := Nat.pow_pos (by decide)

theorem nominal_up (n) : n ≤ 2^23 * nominal n^23 := by
  unfold nominal
  rw [←Nat.pow_mul,←Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (by omega))

theorem nominal_down {n} (u : 0 < n) : nominal n^23 ≤ n := by
  unfold nominal
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
    (Nat.log2_self_le (Nat.ne_of_gt u))

def coeff (D : Nat) := 54*(D+1)*2^23

namespace Problem
variable (a : Problem D E)
def d := height (QRoot.H a.m a.k)
def z := nominal a.n
theorem dpos : 0 < a.d := by unfold d height;omega
theorem zpos : 0 < a.z := nominal_pos _
theorem zle : a.z ≤ a.n :=
  Nat.le_trans (Nat.le_self_pow (by decide : 23 ≠ 0) _)
    (nominal_down (by have := a.two;omega))

def settings : Settings := ⟨a.d,a.z,a.zpos⟩
noncomputable def top (W : Nat) : Ladder W a.site (8+1) := a.settings.stairs W a.drawing (8+1)
noncomputable def mapData (W : Nat) := a.settings.static W a.drawing (8+1)
noncomputable def branch : Branch a.site := a.settings.branch a.drawing 8

theorem atTop (W : Nat) : (a.top W).branch = a.branch := rfl
theorem width : a.drawing.b.p.holes ≤ 50 := Nat.le_trans (Nat.le_of_eq a.holes) (by decide)

theorem proper (W : Nat) (j : (a.top W).branch.C.I) :
    ((a.top W).next j).Fits a.d a.z :=
  a.settings.branches W a.drawing 8 a.width a.dpos (Nat.le_refl _) j

theorem volume : a.board.p.h ≤ coeff D*a.z^23 := by
  have h : a.r ≤ (D+1)*a.n := by
    unfold r;rw [Nat.succ_mul];exact Nat.add_le_add a.sparse a.few
  unfold coeff z
  rw [Nat.mul_assoc _ (2^23),Nat.mul_assoc]
  exact Nat.mul_le_mul_left 54 (Nat.le_trans h (Nat.mul_le_mul_left _ (nominal_up _)))

theorem surface :
    a.z^8*a.branch.C.dimension ≤ 2*a.board.p.h ∧
    area a.d (a.z^8)*a.branch.C.len ≤ area a.d (a.z^8)+2*a.d*a.board.p.h := by
  have t := (a.settings.bound a.drawing 8 a.dpos (Nat.le_refl _)).2
  have h : mass (a.z^8) a.drawing.b.p = a.board.p.h := by
    change a.board.p.h+a.z^8*a.board.p.marks = _
    rw [a.corners,Nat.mul_zero,Nat.add_zero]
  change a.z^8*a.branch.C.dimension ≤ 2*mass (a.z^8) a.drawing.b.p ∧
    area a.d (a.z^8)*a.branch.C.len ≤ area a.d (a.z^8)+2*a.d*mass (a.z^8) a.drawing.b.p at t
  rwa [h] at t

theorem dimension : a.branch.C.dimension ≤ 2*coeff D*a.z^15 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=8) a.zpos)
  apply Nat.le_trans a.surface.1
  apply Nat.le_trans (Nat.mul_le_mul_left _ a.volume)
  rw [show 23 = 8+15 from rfl,Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem count : a.branch.C.len ≤ (floorSize a.d+2*a.d*coeff D)*a.z^7 := by
  have m : 0 < a.z^16 := Nat.pow_pos a.zpos
  have h : a.z^16 ≤ area a.d (a.z^8) := by
    rw [area,←Nat.pow_add]
    exact Nat.le_mul_of_pos_left _ (by have := QPiece.enough a.d;omega)
  apply Nat.le_of_mul_le_mul_left _ m
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  apply Nat.le_trans a.surface.2
  apply Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left (floorSize a.d) (show a.z^8*a.z^8 ≤ a.z^23 by
      rw [←Nat.pow_add]; exact Nat.pow_le_pow_right a.zpos (by decide)))
    (Nat.mul_le_mul_left _ a.volume))
  rw [show 23 = 16+7 from rfl,Nat.pow_add,Nat.add_mul,Nat.mul_add]
  exact Nat.le_of_eq (by ac_rfl)

end Problem
end Planar.SCPU
