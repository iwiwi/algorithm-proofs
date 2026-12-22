module

public import RangeMode.AgBackupRows

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def engineWork (a : Band.Params) := surveyWork a+a.d*(8*a.W/a.t)

theorem survey_engine (a : Band.Params) : surveyWork a≤engineWork a :=
  Nat.le_add_right ..

theorem backup_engine {a : Band.Params} (z : Geometry a) (A : List Nat) :
    backupCost z A≤engineWork a :=
  Nat.add_le_add (survey_graph _ (by decide)) (Nat.mul_le_mul_left _
    ((Nat.le_div_iff_mul_le a.tp).mpr (a.extra_space z.grid rfl _)))

theorem engine_cheap : affordable (fun a _ => engineWork a) := by
  apply survey_cheap.add
  refine ⟨32,fun i j h => ?_⟩
  have hm := i.a.scale_le h
  have hn := Nat.le_trans (Nat.mul_le_mul_left (8*i.a.W/i.a.t) hm) (Nat.div_mul_le_self ..)
  rw [Nat.mul_assoc,Nat.mul_comm i.a.d]
  apply Nat.le_trans (Nat.mul_le_mul hn i.a.dq)
  have hw := Nat.mul_le_mul_left 8 i.link.space
  unfold Subject.simpleTime
  rw [←Nat.mul_assoc] at hw
  exact Nat.le_trans (Nat.mul_le_mul_right _ hw) (Nat.le_of_eq (Nat.mul_assoc ..))

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)}

theorem Both.engine (h : Both e a A z) :
    Writes e (fun i => (z i).grid.size ((a i).common.P (A i)))
      (fun i => (z i).grid.writeEngine ((a i).common.P (A i)))
      (fun i => engineWork (a i)) (fun i => gridSpace (a i)) :=
  Writes.join (((Survey.dense h.toRefs).mono (fun _ => survey_engine _)).space
    (fun _ => Nat.mul_le_mul_right _ (by decide : 24≤2^52)))
    (h.backup.mono (fun _ => backup_engine ..))

end RangeMode.AG
