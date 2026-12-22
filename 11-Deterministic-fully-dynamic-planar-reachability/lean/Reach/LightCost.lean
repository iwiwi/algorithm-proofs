module
public import Reach.HeadChoice

@[expose] public section

/-! Charge all candidate-class lengths together, including empty classes. Indexing and selecting the minimum are soft-linear. -/
namespace Reach.Remainder
open Alg Word
variable {I J X : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {Q W : List Nat} {T : Tree Nat} {m n R i j x y z : Nat}

variable {G : I → Wave.Arcs} {A : I → Tree Nat} {L : I → List Nat} {r u : I → Nat}

theorem run_scores (e : Quick Γ G) (q : Quick Γ u)
    (z : bounded Γ.size (fun i => (G i).length)) :
    Makes Γ (fun i => scores (G i) (u i)) (fun i => (G i).length + u i) := by
  apply (e.group.relax (b:=fun i => (G i).length + u i) (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p t
  apply ((p.get q).range.relax (b:=fun j => (G (π j)).length+u (π j))
    (fun _ => Nat.le_add_left ..)).join
  intro K Ω ρ v a
  have b := a.thread (op:=fun k x => (count (G (π (ρ k))) x,x))
    (w:=fun k => count (G (π (ρ k)))) (by
      intro M Φ σ x g _ y
      exact ((g.get (v.get t)).bucket y |>.length
        (((p.compose v).compose g |>.small z).le (fun _ => bucket_length _))).pair (y.cost _))
  exact b.relax (by
    intro k; rw [tally,List.length_range,sum_eq]
    exact Nat.add_le_add_right (sum_le ..) _)

theorem run_light (e : Quick Γ G) (q : Quick Γ u)
    (z : bounded Γ.size (fun i => (G i).length)) :
    Makes Γ (fun i => light (G i) (u i)) (fun i => (G i).length + u i) := by
  apply (run_scores e q z).join
  intro J Δ π p t
  apply ((Radix.run t).relax (b:=fun j => (G (π j)).length+u (π j))
    (by intro j; simp [scores])).join
  intro K Ω ρ v a
  exact (a.headD (pair0 _)).second.cost _

theorem make_entries (t : Quick Γ A) (v : Quick Γ r) (l : Quick Γ L) :
    Makes Γ (fun i => entries (A i) (r i) (L i)) (fun i => (L i).length) :=
  l.map (m:=fun i x => (Distance.level (A i) x % r i,x))
    (fun _ _ _ p _ q => (((p.get t).lookup q (constant _ 0)).mod (p.get v)).pair q)

theorem run_pick (t : Quick Γ A) (v : Quick Γ r) (l : Quick Γ L)
    (z : bounded Γ.size (fun i => (L i).length)) :
    Makes Γ (fun i => pick (A i) (r i) (L i)) (fun i => (L i).length) := by
  apply (make_entries t v l).join
  intro J Δ π p a
  apply (p.lift (l.length z)).join
  intro K Ω ρ u b
  have w := p.compose u
  apply (run_light (u.get a) ((w.get v).min b.succ)
    ((w.small z).le (by intro j; simp [entries]))).slow
  exact (Soft.point (by intro i; simp [entries])).plus
    (Soft.point (by intro i; exact Nat.min_le_right ..))

end Reach.Remainder
