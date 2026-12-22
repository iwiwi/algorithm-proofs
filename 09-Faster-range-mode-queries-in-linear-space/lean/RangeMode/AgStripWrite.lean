module

public import RangeMode.AgCatalogWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

theorem strip_cost (a : Band.Params) (A : List Nat) {j : Nat} (hj : j<a.u) :
    (a.strip j hj).size A≤engineWork a :=
  Nat.le_trans (survey_chunk _ (Nat.le_trans (strip_bound a A hj)
    (Nat.mul_le_mul_right _ (by decide)))) (survey_engine _)

theorem space_cost (a : Band.Params) {j : Nat} (hj : j<a.u) :
    (a.strip j hj).space≤surveyWork a :=
  survey_chunk _ (Nat.le_trans (strip_extent a hj) (Nat.mul_le_mul_right _ (by decide)))

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {j : I → Nat} {hi : ∀ i, j i<(a i).u}

theorem StripPlan.sideWrite (h : StripPlan e a A j hi) (left : Bool) :
    Writes e (fun i => ((a i).strip (j i) (hi i)).cells)
      (fun i => ((a i).strip (j i) (hi i)).side ((a i).common.P (A i)) left)
      (fun i => surveyWork (a i)) (fun i => filterSpace (a i)) := by
  unfold Band.Strip.cells Band.Strip.side
  refine (Writes.times (t:=fun i => surveyWork (a i)) (h.lit 4 (by decide))
    (fun i => Nat.lt_of_lt_of_le (Wp (a i)) (surveyW _)) ?_).atTime 4
      (fun _ => by omega)
  intro J g f d hf hd _
  exact (h.pull hf).catalog left hd

theorem StripPlan.filters (h : StripPlan e a A j hi) :
    Writes e (fun i => ((a i).strip (j i) (hi i)).space)
      (fun i => ((a i).strip (j i) (hi i)).both ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => filterSpace (a i)) :=
  (h.sideWrite true).join (h.sideWrite false)

theorem SurveyGrid.strip (h : Survey e a A) (hj : Know e j) (hi : ∀ i, j i<(a i).u) :
    SurveyGrid e a A (fun i => Geometry.strip (a i) (j i) (hi i)) := by
  have hv := (h.room.two.capProduct hj h.room).exp h.room
  refine ⟨h,((Addr.literal h.room 8).mul (hv.mul h.slab.addr h.room) h.room).know ?_⟩
  exact h.nat (fun i => (Geometry.strip _ _ (hi i)).bucket_N)

theorem Both.stripFilters (hi : ∀ i, j i<(a i).u)
    (h : Both e a A (fun i => Geometry.strip (a i) (j i) (hi i))) (hj : Know e j) :
    Writes e (fun i => ((a i).strip (j i) (hi i)).fixed)
      (fun i => ((a i).strip (j i) (hi i)).filters ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => gridSpace (a i)) := by
  refine (Survey.screenGrid h.toRefs).join (Writes.join ?_ h.patches)
  apply h.indexed (fun _ => surveyW _) (fun i => space_cost _ (hi i))
  intro J g f hf u
  exact (StripPlan.mk u (hj.pull hf)).filters

theorem Scoring.stripWrite (h : Scoring e a A) (hj : Know e j) (hi : ∀ i, j i<(a i).u) :
    Writes e (fun i => ((a i).strip (j i) (hi i)).size (A i))
      (fun i => ((a i).strip (j i) (hi i)).write (A i))
      (fun i => engineWork (a i)) (fun i => buildSpace (a i)) := by
  apply h.survey (fun _ => survey_engine _) (fun i => strip_cost _ _ (hi i))
  intro J g f hf v
  apply (SurveyGrid.strip v (hj.pull hf) (fun _ => hi _)).both
    (fun _ => survey_engine _) (fun _ => strip_cost _ _ (hi _))
  intro K q w hw p
  exact ((p.menuGrid.join (p.stripFilters (fun _ => hi _) (hj.pull (hf.trans hw)))).mono
    (fun _ => survey_engine _)).join p.engine

end RangeMode.AG
