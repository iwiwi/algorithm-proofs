module
public import Reach.RequestMeter

@[expose] public section

/-! Charges for projecting onto the opposite circle and
extracting all the signs with the traversal from Priorities. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush Assembly
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat} {R : List Record} {L : Pieces}

def boxCost (l : List Arc) (pos : Nat → Nat) (m : Nat) :=
  2*l.length+4*m+
  rangeFee (doubled l) (keyList pos m false) m + rangeFee (doubled l) (keyList pos m true) m

theorem box_bound (l pos m) : boxCost l pos m ≤ 42*l.length+16*m := by
  have f (b : Bool) := range_bills (doubled l) (key_order pos m b) m
  have k := f false
  have t := f true
  simp only [boxCost,keyList,List.length_map,List.length_range,double_size] at *
  omega

def crossCost (c : Frame Nat) (l : List Arc) (u : Bool) :=
  let v := exposed c l u
  let s := allAt (c.port (!u)) (List.range (c.len (!u)))
  expense l s + total c + boxCost l (localPos (c.port u) v) v.length

theorem cross_bound (c l u) : crossCost c l u ≤ 46*l.length + 19*total c := by
  have f := (propagate l (startsAt (c.port (!u)) (List.range (c.len (!u))))).1
  have d := box_bound l (localPos (c.port u) (exposed c l u)) (exposed c l u).length
  have e : (exposed c l u).length ≤ c.len u :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have := each_part c u
  have := each_part c (!u)
  simp only [crossCost,allAt,List.length_map,List.length_range] at *
  omega

def heightRate (c : Frame Nat) := 8*(total c).log2 + 16

def inputSize (c : Frame Nat) (l : List Arc) := l.length+total c+1

def reads (c : Frame Nat) (l : List Arc) (u : Bool) :=
  spent (c.len u) (c.port u) l + crossCost c l u + boxCost l (c.port u) (c.len u)

theorem read_bound (g : Drawn c T E) (h : Cert E (graph l) T) (u) :
    reads c l u ≤ heightRate c * (112*inputSize c l) := by
  have q := (table (sourceRows g h u)).2
  have r := box_bound l (c.port u) (c.len u)
  have t := cross_bound c l u
  have v := each_part c u
  have m : 8*(c.len u).log2 + 16 ≤ heightRate c := by
    have := lg_mono v; unfold heightRate; omega
  have b := Nat.mul_le_mul m (Nat.mul_le_mul_left 100
    (show l.length+c.len u ≤ inputSize c l by unfold inputSize; omega))
  have pos : 16 ≤ heightRate c := by unfold heightRate; omega
  have d := Nat.mul_le_mul_right (inputSize c l) pos
  have e : heightRate c * (112*inputSize c l) =
      heightRate c * (100*inputSize c l) + 12 * (heightRate c * inputSize c l) := by
    rw [show 112 = 100+12 by decide,Nat.add_mul,Nat.mul_add]
    ac_rfl
  rw [e]
  unfold reads
  unfold inputSize at *
  omega

end Reach.Code
