module
public import Reach.PlanarEquivalent

@[expose] public section

/-! End-to-end problem statement. A map appears only under an existential
in the promise. Neither the initialization nor a command supplies any
embedding data. No consistency is required between successive maps. -/
namespace Reach.Model

def legalMaps {n : Nat} (G : Graph n) : List (Op n) → Prop
  | [] => True
  | o :: l => Pairs.Surface (after G o) ∧ legalMaps (after G o) l

theorem legalMaps_iff {n : Nat} (G : Graph n) (l : List (Op n)) :
    legalMaps G l ↔ admissible G l := by
  induction l generalizing G with
  | nil => rfl
  | cons o l ih =>
    rw [legalMaps,admissible,ih,Planarity.planar_iff_surface]

/-- The input and all updated supports have independent component
sphere maps. Uniformity, word scale, preprocessing, peak storage, total
edit time and individual query time are part of the assertion. -/
def ExactPlanarRAM : Prop :=
  ∃ (init step : Code) (C d : Nat), 0 < C ∧
    ∀ n : Nat, ∃ s time : Nat,
      let w := C * logScale n
      let K := C * logScale n ^ d
      5 + n ≤ s ∧ s ≤ 2^w ∧ s ≤ K * (n+2) ∧ time^8 ≤ K^8 * (n+2)^5 ∧
      ∀ L : List (Fin n × Fin n), L.Nodup → Pairs.Surface (inputGraph L) →
        5 + 2*L.length ≤ s ∧
        (∃ t M, Run init w s 0 (input L) t M) ∧
        ∀ t M, Run init w s 0 (input L) t M →
          InSpace w s M ∧ t + 5 + 2*L.length ≤ K * (n+2) ∧
          ∀ l, legalMaps (inputGraph L) l →
            (∃ r, execute step w s M l r) ∧
            ∀ r, execute step w s M l r →
              accurate w s time (inputGraph L) l r ∧
              writingTime l r ≤ time * writes l ∧ allTime r ≤ time * l.length

theorem maps_iff_traces : ExactPlanarRAM ↔ OnlineTraces 5 8 := by
  simp only [ExactPlanarRAM,OnlineTraces,correct_trace,legalMaps_iff,
    ←Planarity.planar_iff_surface,bound,Nat.pow_one,Nat.zero_lt_succ,true_and]

theorem verified_planar : ExactPlanarRAM := maps_iff_traces.mpr verified_sequences

end Reach.Model
