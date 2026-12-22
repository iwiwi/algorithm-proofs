module
public import Reach.BayAccess

@[expose] public section

/-! The complete two-orbit scan. A mark table finds the unvisited pins. -/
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

theorem make_rest (q : Quick Γ v) (r : Quick Γ w) (a : ∀ i, (v i).length ≤ n i)
    (b : ∀ i, (w i).length ≤ n i) :
    Makes Γ (fun i => rest (v i) (w i)) n := by
  apply ((Sweeps.make_marks r).relax b).join
  intro J Δ π p t
  exact ((p.get q).filter (m:=fun j x => !Brush.marks (w (π j)) x)
    (fun _ _ _ h _ x => (Sweeps.fast_marks t _ _ _ h x).neg)).relax (fun _ => a _)

theorem make_rings (s : Quick Γ S) (e : ∀ i, Works (S i)) :
    Makes Γ (fun i => rings (S i)) (fun i => (S i).length) := by
  apply ((make_dir s).pair (make_pins s)).join
  intro J Δ π p t
  apply (make_scan (p.get s) t.first t.second (fun _ => e _) (fun _ => List.Subset.refl _)).join
  intro K Ω ρ u y
  apply (y.cost _).pair
  apply (make_rest (u.get t.second) y (n:=fun j => (S (π (ρ j))).length)
    (fun _ => pin_count _) (fun _ => (e _).bound false)).join
  intro M Ξ σ g z
  exact make_scan ((p.compose (u.compose g)).get s) ((u.compose g).get t.first)
    z (fun _ => e _) (fun _ _ h => (rest_iff.mp h).1)

theorem make_labels (d : Quick Γ D) (q : Quick Γ v) :
    Makes Γ (fun i => labels (D i) (v i)) (fun i => (v i).length) := by
  apply (q.filter (m:=fun i => markAt (D i)) (fun _ _ _ p _ x =>
    (fast_keep (fast_get (p.get d) x)).neg)).join
  intro J Δ π p t
  exact (t.map (m:=fun j => pointAt (D (π j))) (fun _ _ _ u _ z =>
    (fast_get ((p.compose u).get d) z).second.second.second.first)).relax
    (fun _ => List.length_filter_le ..)

theorem make_borders (s : Quick Γ S) (e : ∀ i, Works (S i)) :
    Makes Γ (fun i => borders (S i)) (fun i => (S i).length) := by
  apply ((make_dir s).pair (make_rings s e)).join
  intro J Δ π p t
  exact ((make_labels t.first t.second.first).relax (b:=fun j => (S (π j)).length)
    (fun _ => (e _).bound false)).pair
    ((make_labels t.first t.second.second).relax (fun _ => (e _).bound true))

end Reach.Bay
