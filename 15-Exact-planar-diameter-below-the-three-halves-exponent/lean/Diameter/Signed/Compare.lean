module

public import Diameter.Signed.Reduce

@[expose] public section

/-!
# All-source fallback for the finite case
-/

namespace Diameter.Signed

open Planar.QCircuit Planar.Credit Meter

open Price Analysis Multiple

variable {Y F : Type} {n h f k B W M : Nat} {A : Layout (Fin n) Y} {face : Y → F}
  {w : Y → Int} {x y : Fin n} {c : Int} {H : Graph (Fin n)}

variable (S : A.Sphere face n h f) (d : Y) (z : Reduction A w H W n)

def slow (d : Y) (w : Y → Int) (W : Nat) (a : Array Int) :=
  let p := normalize S.vertices (A.vertex d) a
  let q := direct A S.vertices S.darts (trim A w p W) p
  result (Index.fin n) p q

variable {a : Array Int}
include z

theorem slow_report (p : FeasibleData A S.vertices w a) :
    let q := slow S d w W a
    IsReport H q.out.1 q.out.2 ∧ q.work ≤ directFee n h+3*n+3*n+4 := by
  let v := normalize S.vertices (A.vertex d) a
  obtain ⟨δ,m⟩ := realizes S (lo A w v W)
  let t := direct A S.vertices S.darts (trim A w v W) v
  obtain ⟨e,b⟩ := direct_spec S.vertices S.darts v (lo A w v W) m
  have u := restored z (normalized p (A.vertex d)) m
  exact ⟨result_spec (A.vertex d) u e,Nat.le_trans
    (result_cost (Index.fin n) v t (A.vertex d))
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right b _) _) _)⟩

omit z in
def smallCase (d : Y) (w : Y → Int) (W : Nat) :=
  (slowPrice A S.vertices S.darts w).next (slow S d w W)

def smallFee (n h : Nat) := slowFee n h (depth n)+1+(directFee n h+3*n+3*n+4)

theorem small_spec :
    let q := smallCase S d w W
    IsReport H q.out.1 q.out.2 ∧ q.work ≤ smallFee n h := by
  have h := slow_spec S.vertices S.darts (Nat.le_of_lt (depth_lt n)) (original_safe z)
  have u := slow_report S d z h.1
  exact ⟨u.1,Nat.add_le_add (Nat.add_le_add_right h.2 _) u.2⟩

end Diameter.Signed
