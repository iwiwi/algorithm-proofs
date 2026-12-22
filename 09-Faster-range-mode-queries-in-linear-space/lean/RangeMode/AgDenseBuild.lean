module

public import RangeMode.AgDenseTags

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

theorem field_space (a : Band.Params) : Dense.fieldWords a.core≤3*a.W := by
  have hm : a.Z*(a.G*a.d)≤a.W := by
    rw [Nat.mul_comm,←Nat.pow_one a.Z]
    exact gd_budget _ (by decide)
  have hh := gd_W a
  rw [Dense.fieldWords,Dense.mapWords,frameD]
  change a.G*a.d+(a.Z*(a.G*a.d)+a.Z*(a.G*a.d))≤_
  omega

theorem area_space (a : Band.Params) : Dense.area a.core≤3*a.W :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ a.zp) a.H_space

theorem dW (a : Band.Params) : a.d≤a.W := Nat.le_trans (dN a) a.NW

theorem dense_space (a : Band.Params) : Dense.words a.core≤6*a.W := by
  unfold Dense.words
  have := field_space a; have := area_space a; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {n s t z : I → Nat} {v : I → Mem}

theorem Survey.useFields (p : Survey e a A) (ht : ∀ i, surveyWork (a i)≤t i)
    (hm : ∀ i, n i≤t i) (hz : ∀ i, 12*(a i).W+s i≤z i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Described g (fun i => a (f i)) (fun i => A (f i)) →
      Writes g (fun i => n (f i)) (fun i => v (f i)) (fun i => t (f i))
        (fun i => s (f i))) :
    Writes e n v t z := by
  refine ((Survey.fields p).mono (fun i => Nat.le_trans (surveyW _) (ht i))).usingTable
    (b:=s) ?_ ?_ ?_ hm ?_
  · intro i; have := hz i; have := field_space (a i); have := dW (a i); omega
  · intro i; have := hz i; have := field_space (a i); have := Wp (a i); omega
  · intro i; have := ht i; have := field_space (a i); have := budget700 (a i); omega
  intro J g f hf hc
  exact run hf ⟨p.toScoring.pull hf,hc.reader⟩

theorem Survey.dense (p : Survey e a A) :
    Writes e (fun i => Dense.words (a i).core)
      (fun i => Dense.image (a i).core ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => 24*(a i).W) := by
  apply Survey.useFields p (s:=fun i => 12*(a i).W) (fun _ => Nat.le_refl _)
    (fun i => by have := dense_space (a i); have := budget700 (a i); omega)
    (fun _ => by omega)
  intro J g f hf h
  have ht := Survey.fields (p.pull hf)
  exact ((ht.mono (fun _ => surveyW _)).space (fun i => by
    have := dW (a (f i)); omega)).join h.products

end RangeMode.AG
