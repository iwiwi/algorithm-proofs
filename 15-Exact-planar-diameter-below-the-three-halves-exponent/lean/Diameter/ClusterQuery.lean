module

public import Diameter.ClusterIndex

@[expose] public section

namespace Diameter.Cluster
open TimeLine

variable {D F : Type} {P : Ports D} {o : Nat → D} {k n l m r i h fee : Nat}
  {jobs : List (Span (Row D F))} {w : D → Meter Int} {v : D → Int} {target : F}

def locate (book : Atlas D F) (i : Nat) (fallback : F) (w : D → Meter Int) : Meter F :=
  (book.get i).next (search w fallback)

def locateCost (n h fee : Nat) := h+3+(48*n*(h+1)+8)*(fee+2)

variable [DecidableEq D]

theorem locate_spec (p : Proper P k) (lo : l ≤ i) (hi : i < r)
    (ok : Across P o n l r [] jobs) (height : r-l ≤ 2^h)
    (read : reads w v fee) (sk : Balanced P v)
    (short : Short 0 (now i jobs)) (hit : Hits w v target (now i jobs)) (fallback : F) :
    let z := locate (prepare P n h l r [] jobs).out i fallback w
    z.out = target ∧ z.work ≤ locateCost n h fee := by
  obtain ⟨cost,size,serve⟩ := prepare_spec p lo hi ok height
  have data := serve (b:=0) read sk ⟨(ok i lo hi).1,short,hit⟩
  obtain ⟨found,time⟩ := search_spec read data.hit data.short data.shape.bound fallback
  have := Nat.mul_le_mul_right (fee+2)
    (show 0+48*n*(h+1)+4*((prepare P n h l r [] jobs).out.get i).out.length ≤
      48*n*(h+1)+8 by omega)
  exact ⟨found,by simp only [locate,locateCost,Meter.next_work]; omega⟩

theorem whole_cost (p : Proper P k) (nonempty : l < r)
    (ok : Across P o n l r [] jobs) (h : Nat) :
    (prepare P n h l r [] jobs).work ≤
      (jobs.length + 12*(r-l) + h*(36*jobs.length)) * overhead k n := by
  apply Nat.le_trans (prepare_cost p nonempty ok h)
  apply Nat.mul_le_mul_right
  have x := Nat.mul_le_mul_left h
    (show 18*TimeLine.changes l r jobs ≤ 36*jobs.length by
      have := changes_bound l r jobs; omega)
  unfold units
  simp only [List.length_nil]
  omega

end Diameter.Cluster
