module
public import Reach.BayEquations

@[expose] public section

/-! Every equation participates in the wiring and verification scans. Both are charged regardless of consistency. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Sheet} {D : I → Lookup} {P : I → Pair} {t : I → Row}
  {A B : I → Wave.Arcs} {v w : I → List Nat} {n m x y : I → Nat}

open Contours
variable {v : I → List Arc} {T : I → Bits}

theorem make_wire (q : Quick Γ v) (b : Bool) :
    Hub.Built Γ (fun i => wire (v i) b) (fun i => (v i).length) := by
  have g : Soft Γ (fun i => ((v i).filter (fun x => x.2.2 == b)).length)
      (fun i => (v i).length) :=
    Soft.point (fun _ => Nat.le_succ_of_le (List.length_filter_le ..))
  refine ⟨?_,(g.plus g).weaken (by intro; simp [Hub.volume,wire])⟩
  apply (q.filter (m:=fun _ x => x.2.2 == b) ?_).join
  · intro J Δ π p a
    exact ((a.map (m:=fun _ x => (x.1,x.2.1)) (fun _ _ _ _ _ u =>
      u.first.pair u.second.first)).relax (b:=fun i => (v (π i)).length) (fun _ => List.length_filter_le ..)).pair
      ((a.map (m:=fun _ x => (x.2.1,x.2.1)) (fun _ _ _ _ _ u =>
        u.second.first.pair u.second.first)).relax (b:=fun i => (v (π i)).length) (fun _ => List.length_filter_le ..))
  intro J Δ π x p _ t
  exact (Sweeps.xor_fast t.second.second (flag _ b)).neg.congr (by
    intro i; cases (x i).2.2 <;> cases b <;> rfl)

theorem make_eqns (q : Quick Γ v) :
    Makes Γ (fun i => eqns (v i)) (fun i => (v i).length) := by
  apply (q.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ t => t.first)).join
  intro J Δ π p d
  exact Hub.solve ((make_wire q false).get p) ((make_wire q true).get p) d
    (Soft.point (by intro; simp))

theorem make_passes (q : Quick Γ v) (z : Quick Γ T) :
    Makes Γ (fun i => passes (v i) (T i)) (fun i => (v i).length) := by
  apply (q.filter (m:=fun i => fails (Hub.sign (T i))) ?_).join
  · intro J Δ π p w; exact w.isEmpty.cost _
  intro J Δ π x p _ t
  exact Sweeps.xor_fast t.second.second (Sweeps.xor_fast
    (Hub.fast_sign (p.get z) t.first) (Hub.fast_sign (p.get z) t.second.first))

end Reach.Bay
