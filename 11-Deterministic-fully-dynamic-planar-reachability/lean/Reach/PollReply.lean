module
public import Reach.PollSearch

@[expose] public section

/-! Compute the final search on temporary state, without installing it. This bounds the individual query even at the end of an epoch. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

theorem run_search {E : I → Arcs} {w : I → Nat} (q : Makes Γ E w)
    (t : Soft Γ (fun i => (E i).length) w) (r : Quick Γ x) (v : Quick Γ y) :
    Makes Γ (fun i => Wave.reach (E i) (x i) (y i)) w := by
  apply q.join
  intro J Δ π p z
  exact (z.reach (p.get r) (p.get v)).slow (Soft.reindex p t)

def back (g : Source) (u : Cmd) (L : List Cmd) :=
  Wave.reach (inspect g (u::L)) (node g u.2.1) (node g u.2.2)

theorem read_prepared (v : Prepared Γ G (fun i => u i :: L i)) (t : Quick Γ u)
    (z : Quick Γ (fun i => active (G i) (u i :: L i))) :
    Makes Γ (fun i => back (G i) (u i) (L i)) (fun i => fee (G i)) := by
  obtain ⟨r,k⟩ := v.assemble z
  exact run_search r k (quick_node v.kept.first t.second.first)
    (quick_node v.kept.first t.second.second)

theorem respond (v : Phase Γ G (fun i => u i :: L i))
    (t : Quick Γ u) (z : Quick Γ (fun i => active (G i) (L i))) :
    Makes Γ (fun i => back (G i) (u i) (L i)) (fun i => fee (G i)) := by
  apply v.extract.join
  intro J Δ π p r
  have d := v.build p r
  apply (advance d (p.get t) (p.get z)).join
  intro K Ω ρ w a
  exact read_prepared (v.build (p.compose w) (w.get r)) ((p.compose w).get t) a

end
end Reach.Poll
