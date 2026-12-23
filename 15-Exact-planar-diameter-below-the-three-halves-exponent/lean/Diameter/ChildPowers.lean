module

public import Diameter.CallPowers

@[expose] public section

/-!
# Summing all panels of a child

The two terms in the middle-level exponent are the global map work
and the parent by boundary work. Their extrema occur at opposite ends
of the list of scales.
-/

namespace Diameter.Analysis

open Planar.QCircuit Opening Opening.Panel

def sideExp (i : Nat) := i*Q+5000
def sizeExp (i : Nat) := 2*(i*Q)
def childExp (B W i : Nat) := half+sizeExp i-3*Q+loss B W+40000
def pieceExp (i : Nat) := E-sizeExp i+5000

theorem middle_margin {i : Nat} (lo : low ≤ i) (hi : i < firstLevel B W) :
    E+3000 ≤ middleExp (sideExp i)+300 ∧
    middleExp (sideExp i)+300+1000 ≤ childExp B W i := by
  have lowBound := Nat.le_max_left (E+Q+6200) (3*sideExp i+2*Q+500)
  constructor
  · unfold middleExp
    exact Nat.le_trans (Nat.le_trans (by decide) lowBound) (Nat.le_add_right ..)
  rw [middleExp,left,left,Nat.max_le]
  unfold childExp
  scale_cases B W <;> simp only [sideExp,sizeExp,E,half,Q,high,low] at lo hi ⊢ <;> omega

variable {B W k n h f z t A i j : Nat} {a : Sizes}
  {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {u v : Patch G} {o : Origin G} {y : Supply o.Point k}
  (base : Base B k) (S : G.Sphere face n h f) (size : MapSize B n h f)
  (amp : Magnitudes B a)

include base S size

theorem child_total (r : PatchSize B i u) (hi : E+3000 ≤ j) :
    Power B (exteriorPrice u n h f k (n+h+f+1) (B^j)+u.p.h*u.p.holes) (j+1000) := by
  power_setup base
  have := creation base S size r
  have := size.arcs S u
  have := r.holes
  unfold exteriorPrice Compact.panelsPrice
  variable_cost

include amp

theorem Wide.child (w : Wide B a) (r : PatchSize B (half-4*Q+loss B a.W+5000) u)
    (data : TermSize B a.W z t y) (classes : Power B A (1680*Q+6000)) :
    Carve.ChildLimit u v face n h f (n+h+f+1) z t A (B^(E+half-11*Q+3*loss B a.W+60000)) a (some y) := by
  refine ⟨B^(E+half-11*Q+3*loss B a.W+40000),fun q => w.limits base S size amp q r data classes,?_⟩
  exact (child_total base S size r (j:=E+half-11*Q+3*loss B a.W+40000) (by scale_cases B a.W <;> decide)).lift base.two (by scale_cases B a.W <;> decide)

theorem Narrow.child (w : Narrow a) (lo : low ≤ i) (hi : i < firstLevel B W)
    (r : PatchSize B (sideExp i) u)
    (parent : Power B v.p.h (2*sideExp i+2*Q)) (threshold : Power B a.D (2*sideExp i+2*Q+1)) :
    Carve.ChildLimit u v face n h f (n+h+f+1) 0 0 1 (B^(childExp B W i)) a (o:=o) (k:=k) none := by
  refine ⟨B^(middleExp (sideExp i)+300),fun q =>
    w.limits base S size amp q r parent threshold,?_⟩
  have e := middle_margin lo hi
  exact (child_total base S size r e.1).lift base.two e.2

end Diameter.Analysis
