module

public import RangeMode.AgThreshold

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Digits Sweep

theorem pattern_base (a : Band.Params) : a.zone.base≤a.zone.types :=
  Nat.le_self_pow (Nat.ne_of_gt a.wp) _

theorem patterns_N (a : Band.Params) : a.zone.types≤a.N :=
  Nat.le_trans a.patterns (powerN _ (by decide))

theorem base_N (a : Band.Params) : a.zone.base≤a.N :=
  Nat.le_trans (pattern_base _) (patterns_N _)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {r : Bool} {x y b j l k : I → Nat}

theorem Scalars.wSq (h : Scalars e a) : Know e (fun i => (a i).w^2) :=
  (h.w.addr.powNat h.room 2).know (h.nat (fun _ =>
    Nat.le_trans (Nat.pow_le_pow_left (w_Z _) 2) (powerN _ (by decide))))

theorem Scalars.patternBase (h : Scalars e a) : Know e (fun i => (a i).zone.base) :=
  h.slots.mul h.wSq (h.nat (fun _ => base_N _))

theorem SurveyGrid.below (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G)
    (hb : Know e b) (hu : ∀ i, b i<(a i).G) (hk : Know e k) :
    Test e (fun i => decide (((z i).grid.z r).diff ((a i).common.P (A i)) (y i) (b i) (k i) <
      ((z i).grid.z r).cmp ((a i).common.P (A i)) (x i) (y i) (b i))) (fun i => (a i).Z) := by
  apply (Test.lt h.room (h.value r hx hi hb hu hk) (h.value r hx hi hy hl hk)).congr
  intro i; simp only [bias_lt (h.vBound ..) (h.vBound ..),Sweep.Zone.iff_diff]

theorem SurveyGrid.level (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G)
    (hb : Know e b) (hu : ∀ i, b i<(a i).G) :
    Eval e (fun i => ((z i).grid.z r).level ((a i).common.P (A i)) (x i) (y i) (b i))
      (fun i => edgeWork (a i) 2) := by
  have hc := countBits (b:=fun i k => decide
    (((z i).grid.z r).diff ((a i).common.P (A i)) (y i) (b i) k <
      ((z i).grid.z r).cmp ((a i).common.P (A i)) (x i) (y i) (b i)))
    (t:=fun i => (a i).Z) h.room h.D (h.nat (fun _ => Geometry.D_N _))
    (fun hf hk _ => (h.pull hf).below r (hx.pull hf) (fun _ => hi _) (hy.pull hf)
      (fun _ => hl _) (hb.pull hf) (fun _ => hu _) hk)
  apply (((hc.sub (h.room.one.eval _)).div (h.bucket.eval _)).mono
    (fun i => scale_by _ (z i).D_d (Nat.le_of_eq (Nat.pow_one _).symm))).congr
  intro i
  exact (threshold_count (z i).D_pos (z i).bp _ _).symm

theorem Directed.entry (h : Directed e a A z r)
    (hl : Know e l) (hu : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G)
    (hk : Know e k) (hv : ∀ i, k i<(a i).w) :
    Eval e (fun i => ((z i).grid.z r).entry ((a i).common.P (A i)) (l i) (x i) (y i) (k i))
      (fun i => edgeWork (a i) 2) := by
  have hp := h.slot hl hu hx hi hk hv
  have hs := h.selected hl hu hx hi hk hv
  have ht := h.level r hx hi hy hj hs (fun _ => Geometry.selected_lt ..)
  have he i := Nat.le_trans (Nat.le_of_lt (((z i).grid.z r).entry_lt
    ((a i).common.P (A i)) (l i) (x i) (y i) (k i))) (base_N (a i))
  unfold Sweep.Zone.entry Digits.pair at he
  exact ((hp.mul h.wSq (h.nat (fun i => Nat.le_trans (Nat.le_add_right ..) (he i)))).eval _).add
    ht (h.nat he)

end RangeMode.AG
