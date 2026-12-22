module

public import RangeMode.AgReferenceBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

set_option exponentiation.threshold 1024

def stageWork (a : Band.Params) (k : Nat) := a.G*a.Q*a.B*a.Z^k

def surveyWork (a : Band.Params) := stageWork a 62

def surveySpace (a : Band.Params) := 2^56*a.W

theorem stage_mono (a : Band.Params) {j k : Nat} (h : j≤k) :
    stageWork a j≤stageWork a k :=
  Nat.mul_le_mul_left _ (a.power h)

theorem stage_init (a : Band.Params) : stageWork a 0=a.G*a.Q*a.B := by
  simp [stageWork]

theorem stage_shift (a : Band.Params) (j k : Nat) :
    stageWork a j*a.Z^k=stageWork a (j+k) := by
  rw [stageWork,stageWork,Nat.pow_add,Nat.mul_assoc]

theorem stage_near (a : Band.Params) {k : Nat} (hk : k≤960) :
    near a k≤stageWork a 0 := by
  have hh : a.M*a.Z^k≤a.B := by
    rw [a.M_eq,←Nat.pow_add]
    exact Nat.le_trans (a.power (by omega)) a.strong
  have hv := Nat.le_mul_of_pos_right a.V (Nat.mul_pos a.tp (Nat.mul_pos a.wp (Nat.pow_pos (n:=2) a.tp)))
  have hq : a.V≤a.Q := by rw [←a.eqQ,Nat.mul_assoc]; exact hv
  rw [stage_init,near,Band.Params.W]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a.Q hq))
  have hs := Nat.mul_le_mul_left (a.G*a.Q) hh
  rw [←Nat.mul_assoc,Nat.mul_right_comm _ a.Q,a.GQ] at hs
  exact hs

theorem survey_near (a : Band.Params) {k : Nat} (hk : k≤960) :
    near a k≤surveyWork a :=
  Nat.le_trans (stage_near a hk) (stage_mono a (Nat.zero_le _))

theorem surveyW (a : Band.Params) : a.W≤surveyWork a :=
  Nat.le_trans (W_near a 1) (survey_near a (by decide))

theorem survey_graph (a : Band.Params) {k : Nat} (hk : k≤62) :
    graphTime a*a.Z^k≤surveyWork a := by
  have hd : a.d≤a.M*a.B := by
    rw [a.M_eq,Nat.mul_comm]
    exact Nat.le_trans a.small (Nat.mul_le_mul_left _ (a.power (by decide)))
  apply Nat.mul_le_mul _ (a.power hk)
  unfold graphTime pairCount
  apply Nat.le_trans (Nat.mul_le_mul_left _ hd)
  rw [←Nat.mul_assoc,Nat.mul_assoc a.G a.G,a.GQ]
  exact Nat.le_refl _

theorem survey_ref (a : Band.Params) : refsTime a≤surveyWork a := by
  have hd : steps a.d a.Z≤a.d*a.Z^2 :=
    scale_by a (Nat.le_refl _) (Nat.le_of_eq (Nat.pow_one _).symm)
  have hu : steps a.G (steps a.d a.Z)≤a.G*a.d*a.Z^3 := by
    rw [Nat.mul_assoc,Nat.pow_succ,←Nat.mul_assoc a.d]
    exact step_le (twoZ a) (Nat.le_refl _) hd (Nat.mul_pos a.dp (Nat.pow_pos a.zp))
  have ht : refWork a a.Z≤graphTime a*a.Z^4 := by
    unfold graphTime pairCount
    rw [Nat.mul_assoc a.G a.G,Nat.mul_assoc a.G (a.G*a.d),Nat.pow_succ,
      ← Nat.mul_assoc (a.G*a.d)]
    exact step_le (twoZ a) (Nat.le_refl _) hu
      (Nat.mul_pos (Nat.mul_pos a.gp a.dp) (Nat.pow_pos a.zp))
  rw [refsTime,Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
  rw [Nat.mul_assoc,← Nat.pow_succ]
  exact survey_graph a (by decide)

theorem survey_cheap : affordable (fun a _ => surveyWork a) := by
  refine ⟨4,fun i j h => ?_⟩
  have ht : surveyWork i.a*2^j≤stageWork i.a 64 := by
    have hh := i.a.scale_le h
    have hu := Nat.le_trans hh (Nat.le_trans i.a.tiny (Nat.le_self_pow (by decide : 2≠0) _))
    exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (Nat.le_of_eq (stage_shift i.a 62 2))
  have hs : stageWork i.a 64=i.a.N*i.a.Q := by
    rw [stageWork,←i.a.M_eq,←i.a.QB]
    calc
      _=i.a.G*i.a.M*i.a.B*i.a.Q := by ac_rfl
      _=_ := by rw [i.a.GQ]
  rw [hs] at ht
  exact Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.le_trans i.a.NW i.link.space)) (Nat.le_of_eq (Nat.mul_assoc ..)))

end RangeMode.AG
