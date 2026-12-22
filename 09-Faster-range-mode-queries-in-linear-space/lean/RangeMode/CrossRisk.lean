module

public import RangeMode.CrossEuclidean

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

/-- Fold over a contiguous index range, retaining only the running sum. -/
def collect (n : Nat) (f : Nat → Work Nat) : Work Nat :=
  ⟨total n (fun i => (f i).val),16+total n (fun i => 16+(f i).time)⟩

theorem collect_cost {n T : Nat} {f : Nat → Work Nat} (h : ∀ i < n, (f i).time ≤ T) :
    (collect n f).time ≤ 16+n*(16+T) :=
  Nat.add_le_add_left (total_bound (fun i hi => Nat.add_le_add_left (h i hi) 16)) _

theorem collect_eq {n k : Nat} {f : Nat → Work Nat} {g : Nat → Nat → Nat}
    (h : ∀ i < n, (f i).val = total k (fun z => g z i)) :
    (collect n f).val = total k (fun z => total n (g z)) := by
  rw [total_flip]; exact total_congr h

namespace Spec

def levels (s : Spec) := s.N.log2+1

def countRisk (s : Spec) (t o n : Nat) (x y : Point) : Work Nat :=
  let c := Floors.count s.C s.R (gap x.id y.id) o n
  let r := collect (s.U+1) (fun d =>
    Floors.count s.C s.R (gap (x.rank+t+d) y.rank) o n)
  ⟨c.val+r.val,512+c.time+r.time⟩

def singleTime (s : Spec) := 1024+(s.U+2)*(16+300*s.levels)

theorem countRisk_ok (s : Spec) (t o n : Nat) (x y : Point) :
    (s.countRisk t o n x y).val = total n (fun z => s.risk (o+z) t x y) := by
  rw [countRisk]
  simp only [Floors.count_ok s.hc s.hr,risk,clash,total_add,collect]
  rw [total_flip (s.U+1)]

theorem countRisk_time (s : Spec) (t o n : Nat) (x y : Point) :
    (s.countRisk t o n x y).time ≤ s.singleTime := by
  have hc := Floors.count_cost s.C s.R (gap x.id y.id) o n
  have hr := collect_cost (n := s.U+1) (fun d _ =>
    Floors.count_cost s.C s.R (gap (x.rank+t+d) y.rank) o n)
  rw [singleTime,Nat.succ_mul (s.U+1)]
  dsimp only [countRisk,levels,N]; omega

def countBox (s : Spec) (t o n : Nat) (x y : Strip) (c : Cursor) : Work Nat :=
  if s.live c then
    collect s.w fun a => collect s.w fun b =>
      s.countRisk t o n (s.sliceAt x c.1 a) (s.sliceAt y c.2 b)
  else ⟨0,16⟩

def boxTime (s : Spec) := 16+s.w*(16+(16+s.w*(16+s.singleTime)))

theorem countBox_ok (s : Spec) (t o n : Nat) (x y : Strip) (k : Nat) :
    (s.countBox t o n x y (s.pos x y k)).val = total n (fun z => s.loss (o+z) t x y k) := by
  unfold countBox loss visit
  split
  · rename_i h
    simp only [h,ite_true,pieces,box]
    apply collect_eq; intro a _
    apply collect_eq; intro b _
    exact countRisk_ok _ _ _ _ _ _
  · rename_i h
    simp [h,total_const]

theorem countBox_time (s : Spec) (t o n : Nat) (x y : Strip) (c : Cursor) :
    (s.countBox t o n x y c).time ≤ s.boxTime := by
  unfold countBox boxTime
  split
  · exact collect_cost (fun a _ => collect_cost (fun b _ => countRisk_time _ _ _ _ _ _))
  · exact Nat.le_add_right _ _

end Spec

end RangeMode.Cross
