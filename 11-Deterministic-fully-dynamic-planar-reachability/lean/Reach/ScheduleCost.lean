module
public import Reach.ScheduleQuick

@[expose] public section

/-! Total soft-linear bill for both traversals, with data-dependent digit count and all adjacency lists rebuilt. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A B : I → State} {Z : I → Call} {U : I → Nat} {G : I → Wave.Arcs}
  {W : I → List Nat} {D : I → Tree LR.Key}

theorem queue_length (A : State) (E : Wave.Arcs) : (queue A E).length ≤ E.length := by
  rw [queue,List.length_map]; exact List.length_filter_le ..

theorem sorted_length (A : State) (E : Wave.Arcs) :
    (Radix.sort (queue A E)).length ≤ E.length := by
  rw [(Radix.sort_perm _).length_eq]; exact queue_length ..

theorem read_schedule (t : Quick Γ A) (e : Quick Γ G)
    (d : Quick Γ (fun i => answers (A i) (G i))) :
    Makes Γ (fun i => schedule (A i) (G i)) (fun i => (G i).length) := by
  apply (read_queue t e d).join
  intro J Δ π p r
  apply ((Radix.run r).relax (b:=fun j => (G (π j)).length) (fun _ => queue_length ..)).join
  intro K Ω ρ g s
  apply ((s.map (m:=fun _ => Prod.snd) (fun _ _ _ _ _ q => q.second)).relax
    (b:=fun k => (G (π (ρ k))).length) (fun _ => sorted_length ..)).join
  intro M Φ σ u v
  exact v.reverse.relax (by intro m; rw [List.length_map]; exact sorted_length ..)

theorem read_again (t : Quick Γ A) (e : Quick Γ G) (w : Quick Γ W)
    (d : Quick Γ (fun i => answers (A i) (G i)))
    (z : bounded Γ.size (fun i => (G i).length + (W i).length)) :
    Makes Γ (fun i => again (A i) (G i) (W i)) (fun i => (G i).length + (W i).length) := by
  apply ((read_schedule t e d).relax (b:=fun i => (G i).length + (W i).length)
    (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p r
  apply ((p.lift (read_seeds t w)).relax (b:=fun j => (G (π j)).length + (W (π j)).length)
    (fun _ => Nat.le_add_left ..)).join
  intro K Ω ρ g s
  have b (k : K) : (schedule (A (π (ρ k))) (G (π (ρ k)))).length +
       ((start (A (π (ρ k))) (W (π (ρ k)))).map real).length ≤
       (G (π (ρ k))).length + (W (π (ρ k))).length := by
    rw [List.length_map]; exact Nat.add_le_add (schedule_length ..) (start_length ..)
  exact (travel (g.get r) s (((p.compose g).small z).le b)).relax b

theorem run_survey (e : Quick Γ G) (w : Quick Γ W)
    (z : bounded Γ.size (fun i => (G i).length + (W i).length)) :
    Makes Γ (fun i => survey (G i) (W i)) (fun i => (G i).length + (W i).length) := by
  apply (build_analysis e w z).join
  intro J Δ π p d
  exact (d.first.cost _).pair ((d.second.first.cost _).pair
    (read_again d.first (p.get e) (p.get w) d.second (p.small z)))

end Reach.DF
