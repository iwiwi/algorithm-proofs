module
public import Reach.ForkBatch

@[expose] public section

/-! Uniform end-to-end evaluator for the branch-sign and comparison-key stage. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}
variable {R : I → List Arm} {L : I → List Leaf} {A : I → List Span} {Q : I → List Row}
  {n : I → Nat}

theorem run_rows (q : Quick Γ Q) (e : Quick Γ L)
    (u : Soft Γ (fun i => (Q i).length) n) (v : Soft Γ (fun i => (L i).length) n) :
    Makes Γ (fun i => resolve (Q i) (L i)) n := by
  have a := Hub.pack forceIndex fast_focus fast_node q e u v
  have b := Hub.pack tieIndex fast_hub fast_node q e u v
  have c := Hub.pack conflictIndex fast_focus fast_focus q q u u
  have l := q.map (m:=fun _ => focus) (fun _ _ _ _ _ t => fast_focus t)
  have r := q.map (m:=fun _ => hub) (fun _ _ _ _ _ t => fast_hub t)
  have w : Makes Γ (fun i => starts (Q i)) n :=
    Hub.combine (l.slow u) (r.slow u) (u.weaken (by intro i; simp))
  apply w.join
  intro J Δ π p seeds
  exact Hub.solve ((a.plus b).get p) (c.get p) seeds
    (Soft.reindex p ((u.plus u).weaken (m:=fun i => (starts (Q i)).length) (by intro i; simp [starts])))

theorem write_keys (q : Quick Γ Q) (e : Quick Γ L)
    (u : Soft Γ (fun i => (Q i).length) n) (v : Soft Γ (fun i => (L i).length) n) :
    Makes Γ (fun i => solveRows (Q i) (L i)) n := by
  apply (run_rows q e u v).join
  intro J Δ π p t
  apply (t.cost _).pair
  apply Makes.slow _ (Soft.reindex p u)
  apply (p.get q).map (m:=fun j (a : Row) =>
    (name a.1.1,rankKey (resolve (Q (π j)) (L (π j))) a))
  intro K Ω ρ x w _ k
  exact k.first.first.first.pair ((Hub.fast_sign (w.get t) (fast_focus k)).pair
    (k.first.second.second.first.pair (fast_lo k.first)))

theorem compute (b : Quick Γ R) (e : Quick Γ L) :
    Makes Γ (fun i => solution (R i) (L i)) (fun i => (R i).length+(L i).length) := by
  apply (batch_rows b e).join
  intro J Δ π p q
  exact write_keys q (p.get e) (Soft.point (by intro j; simp [rows]; omega))
    (Soft.point (by intro j; omega))

theorem answer_length (R : List Arm) (L : List Leaf) : (solution R L).2.length = R.length := by
  simp [solution,solveRows,rows]

end Reach.LR
