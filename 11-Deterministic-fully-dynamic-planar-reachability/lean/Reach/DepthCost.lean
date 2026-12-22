module
public import Reach.DepthStep

@[expose] public section

/-! Cost of the stack phase including all data-dependent bounds. The input lengths need only fit polynomially many word values. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}

variable {G L : I → Wave.Arcs} {D : I → Tree (List Nat)} {Q : I → Job} {n : I → Nat}

theorem run_loop (e : Quick Γ G) (d : Quick Γ (fun i => group (G i)))
    (q : Quick Γ Q)
    (z : bounded Γ.size (fun i => (Q i).1.2 + rank (G i) (Q i)))
    (m : Soft Γ (fun i => rank (G i) (Q i)) n) :
    Makes Γ (fun i => finish (G i) (Q i)) n := by
  obtain ⟨c,k⟩ := e.bound.common (q.bound.pair z)
  let P (i : I) := fits (words (Γ.size i) c) (G i)
  have sm : BoundedOn Γ.size P := bounded.fromCases ⟨c,fun _ _ u => u.1⟩
  have g : Progress P (fun _ => cont) (fun i => step (group (G i))) (fun i => finish (G i))
      (fun i => cost (group (G i))) (fun i => rank (G i)) := by
    constructor
    · intro i q y l
      refine ⟨fits_step (k i).1 (k i).2.1 y l,?_,pay _ _ l⟩
      exact ((finish.eq_1 (G i) q).trans (dite_eq_left l)).symm
    intro i q y l
    have v : q.2 = [] := List.isEmpty_iff.mp (by simpa [cont] using l)
    rw [cost,v]; exact Nat.zero_le _
  apply while_do q sm (fun i => ⟨(k i).2.2.1,(k i).2.2.2⟩) g
  · intro J Δ π x p r f
    exact r.second.isEmpty.neg
  · intro J Δ π x p r f
    exact run_step (p.get d) r
  · intro J Δ π x p r f
    exact (r.first.congr (by
      intro j; dsimp only; rw [finish.eq_1,dite_eq_right (Bool.eq_false_iff.mp (f j).2)])).cost _
  · exact m
  · exact fun _ => rfl

theorem run_dfs (e : Quick Γ G) (l : Quick Γ L)
    (z : bounded Γ.size (fun i => (G i).length + (L i).length)) :
    Makes Γ (fun i => execute (G i) (L i)) (fun i => (G i).length + (L i).length) := by
  let n := fun i => (G i).length + (L i).length
  apply (e.group.relax (b:=n) (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p d
  apply (p.lift ((init_stack l).relax (b:=n) (fun _ => Nat.le_add_left ..))).join
  intro K Ω ρ w r
  have q : Quick Ω (fun k => (empty,(L (π (ρ k))).map request)) :=
    ((leaf _).pair (constant _ 0)).pair r
  apply run_loop ((p.compose w).get e) (w.get d) q
  · have b : bounded Ω.size (fun k => (G (π (ρ k))).length + (L (π (ρ k))).length) :=
      (p.compose w).small z
    apply ((b.add b).add b).le
    intro j; rw [initial_rank]; unfold empty; dsimp only; omega
  have v : Soft Ω (fun k => n (π (ρ k))) (fun k => n (π (ρ k))) :=
    Soft.point (fun _ => Nat.le_succ _)
  exact ((v.plus v).plus v).weaken (by intro j; rw [initial_rank]; unfold n; omega)

end Reach.DF
