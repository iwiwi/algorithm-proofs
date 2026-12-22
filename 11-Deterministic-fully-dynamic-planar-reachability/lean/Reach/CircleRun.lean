module
public import Reach.CircleIndex

@[expose] public section

/-! Charge the two base tables once. Each successor takes polylogarithmic time. -/
namespace Reach.Circles
open Alg Word
variable {X Y I : Type} {Γ : Env I} {r : Nat} {k : Y → Nat} {f : Y → X}

variable [Store X] {L : I → List (Row X)} {T : I → Tables X} {p : I → Row X}

theorem fast_key (X : Type) [Store X] : Fast (@key X) := fun q => q.second.first

theorem prepare (v : Quick Γ L) : Makes Γ (fun i => build (L i)) (fun i => (L i).length) :=
  (Range.build (eqIndex X) false (fast_key X) v).pair (Range.build (gtIndex X) false (fast_key X) v)

theorem follow (q : Quick Γ T) (a : Quick Γ p) :
    Quick Γ (fun i => query (T i) (p i)) :=
  ((Range.fast_seek (gtIndex X) false (fast_key X) q.second a).getD
    ((Range.fast_seek (eqIndex X) false (fast_key X) q.first a).getD a)).second.second

end Reach.Circles
