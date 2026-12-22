module
public import Reach.ForkKeys

@[expose] public section

/-! Construction cost for all branch extrema and outside minima. Each batched index is built once. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}
variable {R : I → List Arm} {L : I → List Leaf} {A : I → List Span} {Q : I → List Row}
  {n : I → Nat}

theorem fast_ht : Fast ht := fun q => q.second.second
theorem fast_lo : Fast lo := fun q => q.second.first
theorem fast_focus : Fast focus := fun q => (constant _ 0).code q.first.second.second.second
theorem fast_hub : Fast hub := fun q => (constant _ 1).code q.first.first.second.first
theorem fast_node : Fast node := fun q => (constant _ 0).code q.first
theorem fast_gate : Fast gate := fun q => q.second.first

theorem make_spans (b : Quick Γ R) (e : Quick Γ L) :
    Makes Γ (fun i => (R i).map (span (L i))) (fun i => (R i).length+(L i).length) := by
  let cost := fun i => (R i).length+(L i).length
  apply ((Range.build holdIndex false fast_ht e).relax (b:=cost) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p q
  apply (p.lift ((Range.build holdIndex true fast_ht e).relax (b:=cost) (fun _ => Nat.le_add_left ..))).join
  intro K Ω ρ u k
  apply Makes.relax (a:=fun j => (R (π (ρ j))).length) _ (fun _ => Nat.le_add_right ..)
  apply ((p.compose u).get b).map (m:=fun j => span (L (π (ρ j))))
  intro X Ξ σ x w _ a
  have z := constant Ξ 0
  have l := (Range.fast_seek holdIndex false fast_ht ((u.compose w).get q) a).getD
    (z.pair (z.pair (fast_gate a)))
  have h := (Range.fast_seek holdIndex true fast_ht (w.get k) a).getD (z.pair (z.pair z))
  exact a.pair ((fast_ht l).pair ((fast_ht h).pair h.first))

theorem make_rows (t : Quick Γ A) :
    Makes Γ (fun i => (A i).map (decorate (A i))) (fun i => (A i).length) := by
  apply (Range.build rivalIndex false fast_lo t).join
  intro J Δ π p q
  apply (p.get t).map (m:=fun j => decorate (A (π j)))
  intro K Ω ρ x u _ k
  have z := constant Ω 0
  have v := (Range.fast_seek rivalIndex false fast_lo (u.get q) k).getD
    (k.first.pair ((fast_gate k.first).pair (z.pair z)))
  exact k.pair (fast_lo v)

theorem batch_rows (b : Quick Γ R) (e : Quick Γ L) :
    Makes Γ (fun i => rows (R i) (L i)) (fun i => (R i).length+(L i).length) := by
  apply (make_spans b e).join
  intro J Δ π p q
  exact (make_rows q).relax (by intro j; simp)

end Reach.LR
