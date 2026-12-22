module

public import RangeMode.AgScreenCodes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Ladder Probe

theorem strideQ (a : Band.Params) {j : Nat} (hj : j≤a.u) : a.stride j≤a.Q :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (course_pos a hj).1) (Nat.le_of_eq (a.cut_eq hj))

theorem cutsQ (a : Band.Params) {j : Nat} (hj : j≤a.u) : a.cuts j≤a.Q :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<a.stride j from Nat.pow_pos (by decide)))
    (Nat.le_of_eq (a.cut_eq hj))

theorem rimTime (a : Band.Params) :
    steps (a.cuts a.u) (listTime a)≤near a 18 := by
  have hl := Nat.mul_le_mul_right (a.B*a.Z^17+1) (cutsQ a (Nat.le_refl _))
  rw [Nat.mul_add a.Q,Nat.mul_one,←Nat.mul_assoc a.Q,a.QB] at hl
  have hh := Nat.mul_le_mul_right (a.Z^17) a.NW
  have hb := Nat.le_trans a.QW (W_near a 17)
  have ht := Nat.mul_le_mul_left (near a 17) a.wide
  change a.cuts a.u*(a.B*a.Z^17+1)≤a.W*a.Z^18
  rw [Nat.pow_succ a.Z 17,←Nat.mul_assoc]
  unfold near at hb ht; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x k j : I → Nat}

theorem Scoring.rangePositive (p : Scoring e a A)
    (hj : Know e j) (hi : ∀ i, j i≤(a i).u)
    (hx : Know e x) (hl : ∀ i, x i<2*(a i).cuts (j i)) (hk : Know e k) :
    Flag e (fun i => decide (0<RangeMode.score ((a i).common.P (A i)) (x i*(a i).stride (j i))
      ((x i+1)*(a i).stride (j i)) (k i))) := by
  have hs := p.stride hj
  have hm i := Nat.le_trans (hl i) (Nat.mul_le_mul_left _
    (Nat.le_trans (cutsQ _ (hi i)) (a i).QN))
  have hu i := Nat.mul_le_mul_right ((a i).stride (j i)) (hl i)
  have hh i : x i*(a i).stride (j i)+(a i).stride (j i)≤2*(a i).Q := by
    have hh := hu i
    rw [Nat.mul_assoc 2,(a i).cut_eq (hi i),Nat.succ_mul] at hh
    exact hh
  have hp := hx.add p.room.one (p.broad (fun i => by have := hm i; omega))
  have h₁ := hx.mul hs (p.broad (fun i => by
    have := hh i; have := (a i).QN; omega))
  have h₂ := hp.mul hs (p.broad (fun i => by
    have := hh i; have := (a i).QN; rw [Nat.succ_mul]; omega))
  exact Flag.lt p.room (Know.zero _) ((p.score h₁ h₂).atKey hk)

theorem Scoring.rimLists (p : Scoring e a A) :
    Writes e (fun i => (a i).last.listSize)
      (fun i => Thin.pack (a i).screen.listSize
        (fun g => (a i).screen.codes ((a i).last.select ((a i).common.P (A i)) g)))
      (fun i => near (a i) 18) (fun i => buildSpace (a i)) := by
  have hc := p.cuts p.lastIndex (fun _ => Nat.le_refl _)
  apply (Writes.grid (t:=fun i => listTime (a i)) hc _).mono (fun i => rimTime (a i))
  intro J g f x hf hx hi
  have pp := p.pull hf
  apply (pp.codes _).space
  · exact fun _ => Nat.mul_le_mul (by decide : 16≤2^58) (Band.Params.QW _)
  constructor
  intro K l u k hu hk _
  exact (pp.pull hu).rangePositive (p.lastIndex.pull (hf.trans hu))
    (fun _ => Nat.le_refl _) (hx.pull hu)
    (fun i => Nat.lt_of_lt_of_le (hi (u i)) (by omega)) hk

end RangeMode.AG
