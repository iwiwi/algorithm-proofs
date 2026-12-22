module

public import RangeMode.AgOrdinates

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)
open Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {x y k : I → Nat}

theorem SurveyGrid.pivotBound (h : SurveyGrid e a A z) (r : Bool) (i : I) (x y : Nat) :
    ((z i).grid.z r).pivot ((a i).common.P (A i)) x y≤(a i).N :=
  center_bound _ (link_small (h.link _)) _ _

theorem SurveyGrid.vBound (h : SurveyGrid e a A z) (r : Bool) (i : I) (x y k : Nat) :
    narrow (a i) (((z i).grid.z r).v ((a i).common.P (A i)) x y k) := by
  have := h.pivotBound r i x y; have := h.yBound r i y k; have := N16 (a i)
  unfold narrow Sweep.Zone.v; omega

theorem SurveyGrid.diffBound (h : SurveyGrid e a A z) (r : Bool) (i : I) (x y k : Nat) :
    narrow (a i) (((z i).grid.z r).diff ((a i).common.P (A i)) x y k) := by
  have := h.yBound r i x k; have := h.yBound r i y k; have := N16 (a i)
  unfold narrow Sweep.Zone.diff; omega

theorem SurveyGrid.value (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G)
    (hk : Know e k) :
    Eval e (fun i => bias (a i) (((z i).grid.z r).v ((a i).common.P (A i)) (x i) (y i) (k i)))
      (fun i => (a i).Z) :=
  h.biased ((h.ordinate r hy hl hk).sub ((h.pivot r hx hi hy hl).residueNat.eval _))
    (fun _ => h.vBound r _ _ _ _)

theorem SurveyGrid.poolValues (h : SurveyGrid e a A z) (r : Bool) :
    PoolValues e a (fun i => (z i).initial (A i) r) :=
  ⟨⟨h.toScalars,fun _ => rfl,fun _ => rfl⟩,h.D,fun i => (z i).D_d,
    fun _ _ _ _ _ _ => h.vBound r _ _ _ _,fun hf => (h.pull hf).value r⟩

theorem Survey.bad (h : Survey e a A)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G) :
    Test e (fun i => (a i).core.bad ((a i).common.P (A i)) (a i).B (x i) (y i))
      (fun i => edgeWork (a i) 2) :=
  (Test.lt h.room (h.B.eval _) (h.load hx hi hy hl)).mono
    (fun _ => scale_by _ (Nat.le_refl _) (Nat.le_of_eq (Nat.pow_one _).symm))

theorem SurveyGrid.ok (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G) :
    Test e (fun i => ((z i).initial (A i) r).E (x i) (y i)) (fun i => edgeWork (a i) 10) := by
  have hm := h.left r hx hy
  have hn := h.right r hx hy
  have hu := Survey.bad h.toRefs hm (fun i => (z i).left_lt r (hi i) (hl i))
    hn (fun i => (z i).right_lt r (hi i) (hl i))
  exact (((Flag.le h.room hm hn).atTime _).and (hu.neg h.room)).mono
    (fun _ => edge_mono _ (by decide))

theorem SurveyGrid.schedule (h : SurveyGrid e a A z) (r : Bool) :
    Schedule e a (fun i => (z i).initial (A i) r) := by
  refine ⟨h.poolValues r,?_⟩
  apply h.printPairs 10
  intro J g f x y hf hx hi hy hl
  exact ((h.pull hf).ok r hx hi hy hl).bit

end RangeMode.AG
