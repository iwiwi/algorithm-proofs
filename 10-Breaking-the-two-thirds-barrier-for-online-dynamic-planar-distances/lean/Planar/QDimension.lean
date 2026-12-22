module
public import Planar.QMerge

@[expose] public section

namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout Planar.Credit

variable {p : Piece} {k : Phase} {d t u : Nat}

namespace Division
variable (C : Division p)

noncomputable def visits (x : Piece) := x.G.vertices.count x.active

noncomputable def dimension := C.sum visits

theorem port_le : C.dimension ≤ C.sum Piece.marks :=
  total_le _ _ _ (fun _ _ => Piece.visible _)

theorem total (t) : C.sum (mass t) = C.sum Piece.h + t*C.sum Piece.marks := by
  simp only [sum,mass,total_add,total_scale]

theorem small (t) : t*C.dimension ≤ C.sum (mass t) := by
  rw [C.total]
  exact Nat.le_trans (Nat.mul_le_mul_left t C.port_le) (Nat.le_add_left _ _)

end Division

theorem mass_local (tu : t ≤ u) (a : fits p d u) : mass t p ≤ 2*area d u := by
  have b := Nat.mul_le_mul tu a.2
  rw [perimeter,Nat.mul_left_comm] at b
  have b' : t*p.marks ≤ area d u := b
  have := a.1
  unfold mass
  omega

theorem area_pos (d : Nat) (p : 0 < t) : 0 < area d t :=
  Nat.mul_pos (by have := enough d; omega) (Nat.mul_pos p p)

namespace Frontier

theorem bound (v : Frontier d t p k) (pt : 0 < t) (pos : 0 < d) (cap : fuel p k ≤ d) :
    v.pack.sum Piece.h + t*v.pack.sum Piece.marks ≤ 2*mass t p ∧
    t*v.pack.dimension ≤ 2*mass t p ∧ area d t*v.pack.len ≤ area d t+2*d*mass t p := by
  obtain ⟨e,n,_⟩ := v.full pt pos cap
  rw [←v.size] at e
  exact ⟨by rwa [←v.pack.total],Nat.le_trans (v.pack.small _) e,by rwa [v.len]⟩

theorem local_bound (v : Frontier d t p k) (pt : 0 < t) (pos : 0 < d) (cap : fuel p k ≤ d)
    (tu : t ≤ u) (a : fits p d u) :
    v.pack.sum Piece.h + t*v.pack.sum Piece.marks ≤ 4*area d u ∧
    t*v.pack.dimension ≤ 4*area d u ∧
    (t*t)*v.pack.len ≤ t*t + 4*d*(u*u) := by
  obtain ⟨e,b,n⟩ := v.bound pt pos cap
  have l := mass_local tu a
  have z := Nat.le_trans n (Nat.add_le_add_left (Nat.mul_le_mul_left (2*d) l) (area d t))
  refine ⟨by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < floorSize d by have := enough d; omega)
  rw [Nat.mul_add,←Nat.mul_assoc]
  unfold area at z
  have eq : 2*d*(2*(floorSize d*(u*u))) = floorSize d*(4*d*(u*u)) := by
    rw [show 4 = 2*2 by decide]
    ac_rfl
  rwa [eq] at z

theorem dyadic (v : Frontier d t p k) (pt : 0 < t) (pos : 0 < d)
    (cap : fuel p k ≤ d) (a : fits p d (2*t)) :
    v.pack.len ≤ 1+16*d ∧ v.pack.dimension ≤ 16*perimeter d t := by
  obtain ⟨_,e,h⟩ := v.local_bound pt pos cap (by omega) a
  have eq : 2*t*(2*t) = 4*(t*t) := by rw [Nat.mul_mul_mul_comm]
  rw [area,eq] at e
  rw [eq] at h
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pt pt)
    rw [Nat.mul_add,Nat.mul_one]
    have split : 4*d*(4*(t*t)) = t*t*(16*d) := by rw [show 16=4*4 by decide]; ac_rfl
    rwa [split] at h
  · apply Nat.le_of_mul_le_mul_left _ pt
    unfold perimeter
    rw [show t*(16*(floorSize d*t)) = 4*(floorSize d*(4*(t*t))) by
      rw [show 16=4*4 by decide]; ac_rfl]
    exact e

end Frontier
end Planar.QPiece
