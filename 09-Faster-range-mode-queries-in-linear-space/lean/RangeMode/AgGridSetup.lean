module

public import RangeMode.AgDirected

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def gridSpace (a : Band.Params) := 2^52*a.W

theorem gridBudget (a : Band.Params) : 64*a.W+gridSpace a≤surveySpace a := by
  unfold gridSpace surveySpace; omega

theorem gridRoom (a : Band.Params) : 2^50*a.W≤gridSpace a :=
  Nat.mul_le_mul_right _ (by decide)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {n t : I → Nat} {v : I → Thin.Mem}

theorem SurveyGrid.both (h : SurveyGrid e a A z) (ht : ∀ i, surveyWork (a i)≤t i)
    (hn : ∀ i, n i≤t i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Both g (fun i => a (f i)) (fun i => A (f i)) (fun i => z (f i)) →
      Writes g (fun i => n (f i)) (fun i => v (f i)) (fun i => t (f i))
        (fun i => gridSpace (a (f i)))) :
    Writes e n v t (fun i => surveySpace (a i)) := by
  have hu i : graphBill (a i) 12≤t i := Nat.le_trans (survey_graph _ (by decide)) (ht i)
  refine (h.schedule false).save hu hn (b:=fun i => 32*(a i).W+gridSpace (a i)) ?_ ?_
  · intro i; have := gridBudget (a i); omega
  intro J g f hf h₀
  refine ((h.pull hf).schedule true).save (fun _ => hu _) (fun _ => hn _)
    (b:=fun i => gridSpace (a (f i))) (fun _ => Nat.le_refl _) ?_
  intro K u w hw h₁
  exact run (hf.trans hw) ⟨h.pull (hf.trans hw),h₀.pull hw,h₁⟩

theorem Test.any {b : I → Nat → Bool} (he : Room e) (hn : Know e n)
    (hx : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Test g (fun i => b (f i) (j i)) (fun i => t (f i))) :
    Test e (fun i => (List.range (n i)).any (b i)) (fun i => steps (n i) (t i)) := by
  apply ((Test.every (b:=fun i j => !(b i j)) he hn (fun hf hj hi =>
    (hx hf hj hi).neg (he.pull hf))).neg he).congr
  intro i
  apply Bool.eq_iff_iff.mpr; simp [AG.every]

end RangeMode.AG
