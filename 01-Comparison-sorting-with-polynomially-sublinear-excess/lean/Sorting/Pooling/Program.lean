module

public import Sorting.Pooling.Allowance

@[expose] public section

/-!
# Parameters shared by the reserve, the three ordinary searches and the six pivot passes
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open Fold Gear
open Tourney (size)
structure Program (Z B M h σ : ℝ) where
  s : Setup Z h
  r : Rig B h
  J : ℕ
  N : ℕ
  μ : ℝ
  δ : ℝ
  τ : ℝ
  mp : 0 < M
  sp : 0 < σ
  np : 0 < N
  few : (N:ℝ) ≤ M/10^10
  lower : B*M/2 ≤ μ*N
  upper : μ*N ≤ B*M
  wins : 6*(B*M) ≤ r.X*((N:ℝ)/10000)
  huge : 100000 ≤ r.H
  slow : τ ≤ 1/100000
  matchSpeed : 6*τ ≤ 1/r.G^10
  slots : Crown.Fits (bank huge) B 1 μ τ J
  outer : Crown.Fits s.outer B 1 r.price δ J
  inner : Reverse s B r.price δ r.κ M σ J
  parts : Divide B r.price δ r.γ M σ
  spare : Allowance B M σ μ (size J) (Index r.H)
  first : Allowance B M σ r.price (size J) (Pt h)
  second : Allowance B M σ r.price (size J) (Start h)
  third : Allowance B M σ r.price 1 (Label h 0)
  later : ∀ j ≤ 6, Allowance B M σ r.price r.m (Label h j)
  earlyThin : Thin M r.κ (size J) (Pt h)
  lateThin : ∀ j ≤ 6, Thin M r.κ r.m (Label h j)

namespace Program
variable {Z B M h σ : ℝ} (q : Program Z B M h σ) {j : ℕ}

def pass (q : Program Z B M h σ) (hj : j+1 ≤ 6) : Pass B h Z M σ j :=
  ⟨q.r,q.s,hj,q.mp,q.sp⟩

def tile (q : Program Z B M h σ) : Tile h :=
  (true,Pt.origin q.s.hp,Pt.origin q.s.wp)

def tag (q : Program Z B M h σ) (j : ℕ) : Label h j :=
  (fun _ => true,q.tile)

def start (q : Program Z B M h σ) : Start h :=
  (Pt.origin q.s.hp,true,⟨0,by decide⟩,Pt.origin q.s.wp)

def gear (q : Program Z B M h σ) : Index q.r.H :=
  ⟨0,by have := q.huge;omega⟩

include q in
theorem pay : 0 < B*M := mul_pos q.r.bp q.mp

theorem size : (q.N:ℝ) ≤ M := by linarith only [q.few,q.mp]

theorem rate : Crown.error B q.r.price ≤ 111/100000*B := by
  unfold Crown.error Crown.fund theta Gear.Rig.price Pair.reward
  linarith only [q.r.bp]

theorem narrow : 800*q.r.κ ≤ B/10^9 := by linarith only [q.r.kt,q.r.bp]

end Program

end
end Sorting.Pooling
