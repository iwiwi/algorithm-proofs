module
public import Reach.BayPulse

@[expose] public section

/-! Construction of the path and extraction of all face-changing steps, with work bounded by the size of the local sheet. -/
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

theorem track_bound (S) : (tracks S).length ≤ 2*S.length := by
  apply Contours.flat_bound
  intro w _
  simp only [out]
  split <;> simp

theorem make_tracks (s : Quick Γ S) :
    Makes Γ (fun i => tracks (S i)) (fun i => (S i).length) := by
  apply s.flatThin (op:=fun _ => out)
  intro J Δ π t p _ q
  have z := empty Δ (X:=Nat × Nat)
  refine ⟨(q.first.pair q.second.second.first).cons
    ((fast_keep q).ifTrue ((q.first.pair q.second.first).cons z) z),?_⟩
  exact (tinyConst _ 2).ofLe (by intro i; simp only [out]; split <;> simp)

theorem make_search (s : Quick Γ S) (u : Quick Γ n)
    (b : bounded Γ.size (fun i => (S i).length)) :
    Makes Γ (fun i => search (S i) (n i)) (fun i => (S i).length) := by
  apply (make_tracks s).join
  intro J Δ π p t
  have a : Soft Δ (fun j => (tracks (S (π j))).length + [n (π j)].length)
      (fun j => (S (π j)).length) := by
    have l : Soft Δ (fun j => (S (π j)).length + 1) (fun j => (S (π j)).length) :=
      Soft.point (fun _ => Nat.le_refl _)
    exact (l.plus l).weaken (by intro j; have := track_bound (S (π j)); simp; omega)
  exact (DF.travel t ((p.get u).cons (empty _)) (a.bound (p.small b))).slow a

theorem make_route (s : Quick Γ S) (u : Quick Γ n) (v : Quick Γ m)
    (z : Quick Γ (fun i => search (S i) (n i)))
    (e : ∀ i, Route (S i) (n i) (m i)) :
    Makes Γ (fun i => route (S i) (n i) (m i)) (fun i => (S i).length) := by
  have r : bounded Γ.size (fun i => slots (S i)) :=
    (s.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ y => y.first)).bounded
  exact (Chase.run (f:=fun i => DF.par (search (S i) (n i)))
    (fun _ _ _ p q => DF.readPar (p.get z) q) v u (r.subset (fun i => (e i).sub))
    (fun i => by rw [route_eq]; exact (Chase.chain (DF.inspected ..) (e i).1).1)).relax (fun i => (e i).length)

theorem make_changes (s : Quick Γ S) (u : Quick Γ n) (v : Quick Γ m)
    (b : bounded Γ.size (fun i => (S i).length)) (e : ∀ i, Route (S i) (n i) (m i)) :
    Makes Γ (fun i => changes (S i) (n i) (m i)) (fun i => (S i).length) := by
  apply ((make_dir s).pair (make_search s u b)).join
  intro J Δ π p t
  apply (make_route (p.get s) (p.get u) (p.get v) t.second (fun _ => e _)).join
  intro K Ω ρ w y
  apply (y.filterMap (m:=fun j => crossing (directory (S (π (ρ j))))
    (search (S (π (ρ j))) (n (π (ρ j))))) ?_).relax (fun _ => (e _).length)
  intro M Ξ σ g f _ q
  have d := (w.compose f).get t.first
  have h := DF.readPar ((w.compose f).get t.second) q
  apply ((((fast_get d h).second.second.first).eqNat q).ifTrue (missing _)
    (fast_get d q).second.second.second.second.second.first.some).congr
  intro i; simp [crossing,jump,next,edge]; rfl

end Reach.Bay
