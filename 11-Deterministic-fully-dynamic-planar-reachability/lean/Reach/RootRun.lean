module
public import Reach.RootBatch

@[expose] public section

/-! End of the static rotation algorithm. All work, including computing a new embedding from an arbitrary symmetric list, is included. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A B : I → State} {Z : I → Call} {U : I → Nat} {G : I → Wave.Arcs}
  {W : I → List Nat} {D : I → Tree LR.Key}

theorem make_sources (t : Quick Γ A) (w : Quick Γ W) :
    Makes Γ (fun i => sources (A i) (W i)) (fun i => (W i).length) :=
  w.chooseMap (p:=fun i x => decide (par (A i) x = x)) (m:=fun _ x => (x,x))
    (fun _ _ _ p _ u => (readPar (p.get t) u).eqNat u)
    (fun _ _ _ _ _ u => u.pair u)

theorem make_owners (a : Quick Γ A) (e : Quick Γ G) (w : Quick Γ W) :
    Makes Γ (fun i => owners (A i) (G i) (W i))
      (fun i => (G i).length + (W i).length) := by
  apply ((make_sources a w).relax (b:=fun i => (G i).length + (W i).length)
    (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p r
  apply ((p.get e).search r).relax
  intro j
  rw [sources,roots,List.length_map]
  exact Nat.add_le_add_left (start_length ..) _

theorem computed_ranks (a : Quick Γ A) (b : Quick Γ B)
    (q : Quick Γ (fun i => (answers (A i) (G i)).1))
    (d : Quick Γ (fun i => stems (A i) (G i))) :
    FastRank Γ (fun i => times (A i) (G i) (B i)) := by
  intro J Δ π x y p z u
  exact quick_clock (p.get a) (p.get b) (p.get q) (p.get d) z u

theorem make_atlas (e : Quick Γ G) (w : Quick Γ W)
    (z : bounded Γ.size (fun i => (G i).length + (W i).length)) :
    Makes Γ (fun i => atlas (G i) (W i)) (fun i => (G i).length + (W i).length) := by
  apply (run_survey e w z).join
  intro J Δ π p q
  apply (make_owners q.first (p.get e) (p.get w)).join
  intro K Ω ρ g t
  have u := g.get q
  have l := g.get (p.get e)
  apply ((make_stems u.first l).relax
    (b:=fun i => (G (π (ρ i))).length + (W (π (ρ i))).length) (fun _ => Nat.le_add_right ..)).join
  intro M Φ σ v d
  have r := v.get u
  exact ((v.get t).cost _).pair ((make_rotations r.first (v.get l) (v.get t)
    (computed_ranks r.first r.second.second r.second.first d)).relax (fun _ => Nat.le_add_right ..))

end Reach.DF
