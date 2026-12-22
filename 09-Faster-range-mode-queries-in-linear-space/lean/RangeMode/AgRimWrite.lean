module

public import RangeMode.AgBankBuild
public import RangeMode.AgEngineBuild
public import RangeMode.AgMenuWrite
public import RangeMode.AgRimLists

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

theorem survey_chunk (a : Band.Params) {n : Nat} (hn : n≤4096*a.W) :
    n≤surveyWork a := by
  apply Nat.le_trans hn
  apply Nat.le_trans _ (survey_near a (by decide : 3≤960))
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.wide 3)

theorem common_cost (a : Band.Params) (A : List Nat) :
    a.common.words A≤engineWork a := by
  have ht := Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp) (a.common_space A)
  exact Nat.le_trans (survey_chunk _ (Nat.le_trans ht (Nat.mul_le_mul_right _ (by decide))))
    (survey_engine _)

theorem desk_cost (a : Band.Params) : a.grid.words≤surveyWork a := by
  have ht := Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp) a.library.1
  exact survey_chunk _ (Nat.le_trans ht (Nat.mul_le_mul_right _ (by decide)))

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)}

theorem Scalars.slab (h : Scalars e a) : Know e (fun i => (a i).slab) :=
  (h.B.addr.mul ((h.r.sub h.v).addr.exp h.room) h.room).know
    (h.nat (fun _ => (Geometry.rim _).bucket_N))

theorem SurveyGrid.rim (h : Survey e a A) :
    SurveyGrid e a A (fun i => Geometry.rim (a i)) := ⟨h,h.slab⟩

theorem Both.patches (h : Both e a A z) :
    Writes e (fun i => (z i).grid.patchSize+(z i).grid.patchSize)
      (fun i => append (z i).grid.patchSize ((z i).grid.prepare ((a i).common.P (A i)) false)
        ((z i).grid.prepare ((a i).common.P (A i)) true))
      (fun i => surveyWork (a i)) (fun i => gridSpace (a i)) :=
  ((h.side false).prepare.join (h.side true).prepare).space
    (fun _ => Nat.mul_le_mul_right _ (by decide))

theorem Survey.screenGrid (h : Survey e a A) :
    Writes e (fun i => (a i).screen.words)
      (fun i => (a i).screen.write ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => gridSpace (a i)) :=
  (Survey.screen h).space (fun _ => Nat.mul_le_mul (by decide) (ZW _))

theorem Scoring.menuGrid (h : Scoring e a A) :
    Writes e (fun i => (a i).common.menuSize)
      (fun i => (a i).common.p.menus ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => gridSpace (a i)) :=
  (h.menus.mono (fun _ => survey_near _ (by decide))).space
    (fun _ => Nat.mul_le_mul_right _ (by decide))

theorem Both.rimCore (h : Both e a A (fun i => Geometry.rim (a i))) :
    Writes e (fun i => (a i).common.core)
      (fun i => append (a i).common.menuSize
        ((a i).common.p.menus ((a i).common.P (A i))) ((a i).grid.filters ((a i).common.P (A i))))
      (fun i => surveyWork (a i)) (fun i => gridSpace (a i)) := by
  have hw : Writes e (fun i => (a i).grid.words)
      (fun i => (a i).grid.write ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => gridSpace (a i)) :=
    h.indexed (fun _ => surveyW _) (fun _ => desk_cost _) (fun _ u => u.write)
  exact h.menuGrid.join ((Survey.screenGrid h.toRefs).join (hw.join h.patches))

theorem Scoring.rimWrite (h : Scoring e a A) :
    Writes e (fun i => (a i).last.size (A i)) (fun i => (a i).last.write (A i))
      (fun i => engineWork (a i)) (fun i => buildSpace (a i)) := by
  refine (h.rimLists.mono (fun _ => Nat.le_trans (survey_near _ (by decide))
    (survey_engine _))).join ?_
  apply h.survey (fun _ => survey_engine _) (fun _ => common_cost _ _)
  intro J g f _ u
  apply (SurveyGrid.rim u).both (fun _ => survey_engine _) (fun _ => common_cost _ _)
  intro K r v _ p
  exact (p.rimCore.mono (fun _ => survey_engine _)).join p.engine

end RangeMode.AG
