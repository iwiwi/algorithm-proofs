module
public import Reach.DepthQuick

@[expose] public section

/-! From the symmetric graph to the DFS table, signs, and sorting keys, in one soft-linear routine. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A : I → State} {Z : I → Call} {B : I → Nat} {G : I → Wave.Arcs}
  {V : I → List Nat}

def answers (A : State) (E : Wave.Arcs) :=
  LR.solution (tableB A E) (tableE A E)

def analyze (E : Wave.Arcs) (V : List Nat) :=
  (visit E V,answers (visit E V) E)

theorem build_answers (t : Quick Γ A) (e : Quick Γ G) :
    Makes Γ (fun i => answers (A i) (G i)) (fun i => (G i).length) := by
  apply (makeB t e).join
  intro J Δ π p k
  apply (p.lift (makeE t e)).join
  intro K Ω ρ q u
  apply (LR.compute (q.get k) u).slow
  exact (Soft.point (by intro j; exact Nat.le_succ_of_le (lengthB ..))).plus
    (Soft.point (by intro j; exact Nat.le_succ_of_le (lengthE ..)))

theorem travel (e : Quick Γ G) (l : Quick Γ V)
    (z : bounded Γ.size (fun i => (G i).length + (V i).length)) :
    Makes Γ (fun i => visit (G i) (V i)) (fun i => (G i).length + (V i).length) := by
  have u : Makes Γ (fun i => roots (V i)) (fun i => (V i).length) :=
    l.map (m:=fun _ x => (x,x)) (fun _ _ _ _ _ x => x.pair x)
  apply (u.relax (b:=fun i => (G i).length + (V i).length) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p r
  exact (run_dfs (p.get e) r ((p.small z).le (by intro j; simp [roots]))).relax
    (by intro j; simp [roots])

theorem build_analysis (e : Quick Γ G) (l : Quick Γ V)
    (z : bounded Γ.size (fun i => (G i).length + (V i).length)) :
    Makes Γ (fun i => analyze (G i) (V i)) (fun i => (G i).length + (V i).length) := by
  apply (travel e l z).join
  intro J Δ π p t
  exact (t.cost _).pair ((build_answers t (p.get e)).relax (fun _ => Nat.le_add_right ..))

theorem view {E : Wave.Arcs} {V : List Nat}
    (h : ∀ x y, Wave.arc E x y → x ∈ V ∧ Wave.arc E y x) :
    View (visit E V) E :=
  ⟨inspected ..,fun k => seeded _ (h _ _ k).1,fun k => (h _ _ k).2⟩

end Reach.DF
