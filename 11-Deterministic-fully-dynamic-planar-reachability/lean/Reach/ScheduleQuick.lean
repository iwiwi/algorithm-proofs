module
public import Reach.ScheduleForest

@[expose] public section

/-! Building decorated records from the tables of the first walk. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A B : I → State} {Z : I → Call} {U : I → Nat} {G : I → Wave.Arcs}
  {W : I → List Nat} {D : I → Tree LR.Key}

theorem read_priority {K : I → LR.Key} (t : Quick Γ U) (q : Quick Γ K) :
    Quick Γ (fun i => priority (U i) (K i)) :=
  q.first.ifTrue (((t.sub q.second.first).mul t.succ).add (t.sub q.second.second))
    (((t.succ.add q.second.first).mul t.succ).add q.second.second)

theorem read_real (x : Quick Γ U) : Quick Γ (fun i => real (U i)) :=
  (constant _ 0).code x

theorem read_ghost {U V : I → Nat} (x : Quick Γ U) (y : Quick Γ V) :
    Quick Γ (fun i => ghost (U i) (V i)) :=
  (constant _ 1).code (x.code y)

theorem read_next (t : Quick Γ A) (z : Quick Γ Z) :
    Quick Γ (fun i => nextId (A i) (Z i).1 (Z i).2) :=
  (((readPre t z.first).lt (readPre t z.second)).ifTrue (read_real z.second)
    (read_ghost z.first z.second)).congr (by intro i; simp [nextId])

theorem read_tagged (t : Quick Γ A) (d : Quick Γ D) (z : Quick Γ Z) :
    Quick Γ (fun i => tagged (A i) (D i) (Z i)) :=
  (read_priority t.second (d.lookup (z.first.code z.second) ((flag _ false).pair (pair0 _)))).pair
    ((read_real z.first).pair (read_next t z))

theorem read_start (t : Quick Γ A) (w : Quick Γ W) :
    Makes Γ (fun i => start (A i) (W i)) (fun i => (W i).length) :=
  w.filter (m:=fun i x => decide (par (A i) x = x))
    (fun _ _ _ p _ u => (readPar (p.get t) u).eqNat u)

theorem read_seeds (t : Quick Γ A) (w : Quick Γ W) :
    Makes Γ (fun i => (start (A i) (W i)).map real) (fun i => (W i).length) :=
  w.chooseMap (p:=fun i x => decide (par (A i) x = x)) (m:=fun _ => real)
    (fun _ _ _ p _ u => (readPar (p.get t) u).eqNat u)
    (fun _ _ _ _ _ u => read_real u)

theorem directory_length (A : State) (E : Wave.Arcs) : (answers A E).2.length ≤ E.length := by
  simpa [answers,LR.solution,LR.solveRows,LR.rows] using lengthB A E

theorem read_queue (t : Quick Γ A) (e : Quick Γ G) (d : Quick Γ (fun i => answers (A i) (G i))) :
    Makes Γ (fun i => queue (A i) (G i)) (fun i => (G i).length) := by
  apply (d.second.table.relax (b:=fun i => (G i).length) (fun _ => directory_length ..)).join
  intro J Δ π p r
  exact (p.get e).chooseMap (p:=fun j => isBranch (A (π j)))
    (m:=fun j => tagged (A (π j)) (View.directory (A (π j)) (G (π j))))
    (fun _ _ _ f _ u => readBranch (f.get (p.get t)) u)
    (fun _ _ _ f _ u => read_tagged (f.get (p.get t)) (f.get r) u)

end Reach.DF
