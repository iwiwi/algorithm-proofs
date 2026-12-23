module

public import Diameter.Average.Metric

@[expose] public section

/-!
# Reading the reduced distances from the signed graph
-/

namespace Diameter.Average

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W k M s : Nat}
    {w : Y → Int} {H : Graph X} {δ : X → X → Int} {p : X → Int} {o : X}
    {q : Y → Nat}

def universal (n : Nat) := 2*(n*(n*n))

def data (J : Index Y h) (a : Array Int) (i : Y) := (Slots.atKey J a i).toNat

def average (A : Layout X Y) (J : Index Y h) (H : Graph X) (n W : Nat) :=
  ∃ δ, Realizes H δ ∧ ∃ s, 0 < s ∧ Lattice H s ∧
    sumOf (trips A δ) J.list ≤ 12*n*W*s

variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (b : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def recover (W : Nat) (small : W^wider ≤ n) (w : Y → Int) (p : X → Int) :=
  Near.incident S ok d (lo A w p (universal n)) (hi A w p (universal n))
    (allowed b small sparse)

variable (r : Realizes H δ) (toward : ∀ x, Shortest H x o (p x))
    (e : Reduction A w H (universal n) n)

include r toward e

theorem recover_spec :
    let a := recover S ok d b sparse W small w p
    (∀ i, (data S.darts a.out i : Int) = onEdge A δ p i) ∧
    (∀ i, data S.darts a.out i ≤ universal n) ∧
    Power (base n) a.work (lastBudget+150) := by
  have feasible : Feasible (network A w) p := by
    intro x y c z
    obtain ⟨_,l,u⟩ := e.real x y c z
    have t := (exact_price toward).walk l
    simp only [id] at t;omega
  obtain ⟨m,q⟩ := realizes S (lo A w p (universal n))
  have t := restored e feasible q
  obtain ⟨v,u⟩ := Near.incident_spec S ok d (lo A w p (universal n))
    (hi A w p (universal n)) (allowed b small sparse) q
  refine ⟨fun i => ?_,fun i => ?_,u⟩
  · have same := (t (A.End i) (A.vertex i)).agree (r _ _)
    dsimp only at same
    have val := (small_edge r toward A i).1
    unfold data recover
    rw [v]
    unfold onEdge at *
    omega
  have lim : m (A.End i) (A.vertex i) ≤ (universal n : Int) :=
    Int.le_trans ((q _ _).2 _ (.one ⟨i,rfl,rfl,rfl⟩)) (hi A w p (universal n) i)
  unfold data recover
  rw [v];omega

theorem offset (I : Index X n) (x : X) : (p x).natAbs ≤ n*(n*n) := by
  have l := (exact_price toward).normalized I e.full e.small x o
  rwa [(toward o).agree (r o o),r.self,Int.sub_zero] at l

end Diameter.Average
