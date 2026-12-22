module
public import Reach.BayClamp

@[expose] public section

/-! Cost of mode selection and switching potentials per parent-child pair. Parent access is indexed, and the scan only pays for the child's sheet. -/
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
variable {P : I → Sheet} {l r : I → List Arc}

theorem fast_sample (q : Quick Γ (fun i => gear (P i))) (e : ∀ i, Usable (P i))
    (v : Quick Γ t) : Quick Γ (fun i => sample (P i) (t i)) :=
  fast_measure q e v.second.second.second.second.second.first v.second.second.second.first
    v.second.second.second.second.first

theorem make_equations (s : Quick Γ S) (a : Quick Γ (fun i => gear (P i)))
    (c : Quick Γ (fun i => gear (S i))) (e : ∀ i, Usable (P i)) (f : ∀ i, Usable (S i))
    (b : Bool) :
    Makes Γ (fun i => equations (P i) (S i) b) (fun i => (S i).length) := by
  apply (s.filter (m:=fun _ => keep) (fun _ _ _ _ _ x => fast_keep x)).join
  intro J Δ π p t
  apply (t.map (m:=fun j => constraint (P (π j)) (S (π j)) b) ?_).relax
    (fun _ => List.length_filter_le ..)
  intro K Ω ρ x v _ w
  have d := p.compose v
  exact w.second.second.second.first.pair (w.second.second.second.second.first.pair
    (Sweeps.xor_fast (fast_sample (d.get a) (fun _ => e _) w)
      ((flag _ b).ifTrue (fast_sample (d.get c) (fun _ => f _) w) (flag _ false))))

theorem make_select (u : Quick Γ l) (v : Quick Γ r) (h : ∀ i, (l i).length ≤ n i)
    (g : ∀ i, (r i).length ≤ n i) :
    Makes Γ (fun i => select (l i) (r i)) n := by
  apply (((make_eqns u).relax h).pair ((make_eqns v).relax g)).join
  intro J Δ π p t
  apply ((make_passes (p.get u) t.first).relax (b:=fun j => n (π j)) (fun _ => h _)).join
  intro K Ω ρ w y
  exact (y.ifTrue ((flag _ false).pair (w.get t.first))
      ((flag _ true).pair (w.get t.second))).cost _

theorem make_clamp (s : Quick Γ S) (a : Quick Γ (fun i => gear (P i)))
    (c : Quick Γ (fun i => gear (S i))) (e : ∀ i, Usable (P i)) (f : ∀ i, Usable (S i)) :
    Makes Γ (fun i => clamp (P i) (S i)) (fun i => (S i).length) := by
  apply ((make_equations s a c e f false).pair (make_equations s a c e f true)).join
  intro J Δ π p t
  exact make_select t.first t.second
    (by intro; rw [equations,List.length_map]; exact List.length_filter_le ..)
    (by intro; rw [equations,List.length_map]; exact List.length_filter_le ..)

end Reach.Bay
