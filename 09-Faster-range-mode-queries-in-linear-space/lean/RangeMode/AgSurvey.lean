module

public import RangeMode.AgSurveyCost

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

abbrev Survey {I : Type} (e : Env I) (a : I → Band.Params) (A : I → List Nat) :=
  Refs e a A (fun i => (a i).Z)

def reserveRefs (a : Band.Params) := 2^57*a.W

theorem budget700 (a : Band.Params) : 700*a.W≤surveyWork a :=
  Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 700≤8192))
    (Nat.le_trans (near_big a) (survey_near a (by decide)))

theorem ZW (a : Band.Params) : a.Z≤a.W := Nat.le_trans (ZN a) a.NW

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {n t : I → Nat} {v : I → Mem}

theorem Centered.withRefs (p : Centered e a A)
    (hh : ∀ i, surveyWork (a i)≤t i) (hn : ∀ i, n i≤t i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Survey g (fun i => a (f i)) (fun i => A (f i)) →
      Writes g (fun i => n (f i)) (fun i => v (f i)) (fun i => t (f i))
        (fun i => surveySpace (a (f i)))) :
    Writes e n v t (fun i => reserveRefs (a i)) := by
  apply (p.buildRefs.mono (u:=t) (fun i => Nat.le_trans (survey_ref _) (hh i))).usingTable
    (b:=fun i => surveySpace (a i))
  · intro i; have := ZW (a i); have := (a i).zp; unfold reserveRefs; omega
  · intro i; have := ZW (a i); have := (a i).zp; unfold reserveRefs surveySpace; omega
  · exact fun i => Nat.le_trans (ZW _) (Nat.le_trans (surveyW _) (hh i))
  · exact hn
  intro J g f hf hc
  exact run hf ⟨p.pull hf,p.Z.pull hf,⟨fun hu hx hi => (hc.pull hu).at hx hi⟩⟩

theorem Scoring.survey (p : Scoring e a A)
    (hh : ∀ i, surveyWork (a i)≤t i) (hn : ∀ i, n i≤t i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Survey g (fun i => a (f i)) (fun i => A (f i)) →
      Writes g (fun i => n (f i)) (fun i => v (f i)) (fun i => t (f i))
        (fun i => surveySpace (a (f i)))) :
    Writes e n v t (fun i => buildSpace (a i)) := by
  have ht i : graphTime (a i) ≤ surveyWork (a i) := by
    simpa using survey_graph (a i) (by decide : 0≤62)
  apply (p.centers.mono (u:=t) (fun i => Nat.le_trans (ht i) (hh i))).usingTable
    (b:=fun i => reserveRefs (a i))
  · intro i; have := pairW (a i); unfold buildSpace; omega
  · intro i; have := pairW (a i); have := Wp (a i); unfold buildSpace reserveRefs; omega
  · exact fun i => Nat.le_trans (pairW _) (Nat.le_trans (surveyW _) (hh i))
  · exact hn
  intro J g f hf hc
  exact (Centered.mk (p.pull hf) hc).withRefs (fun _ => hh _) (fun _ => hn _)
    (fun hu hs => run (hf.trans hu) hs)

end RangeMode.AG
