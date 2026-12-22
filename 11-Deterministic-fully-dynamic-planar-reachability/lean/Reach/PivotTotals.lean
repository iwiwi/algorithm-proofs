module
public import Reach.PivotLevel

@[expose] public section

/-! Uniform control for all intermediate lists, also when small calls produce no successors. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
variable {L M : List Task} {t r : Task} {U : List Bundle}

theorem advancing (h : Family (Real H pos n)) (a : ∀ t ∈ L, Correct n H pos t) :
    totalOf weight (advance n pos L) ≤ totalOf weight L ∧
    totalOf rowsAt (advance n pos L) ≤ totalOf rowsAt L ∧
    (advance n pos L).length ≤ totalOf rowsAt L ∧
    tally need (prints n pos L) ≤ 6*totalOf rowsAt L := by
  induction L with
  | nil => simp [advance,prints,totalOf,tally_nil]
  | cons t L ih =>
    simp only [List.forall_mem_cons] at a
    obtain ⟨c,d,e,f⟩ := ih a.2
    have j := a.1.charged h
    obtain ⟨g,k⟩ := smaller_task n pos t
    have l := paper_cost n pos t
    have x (w) : totalOf w (t::L) = w t + totalOf w L := rfl
    rw [x,x,show advance n pos (t::L) = (process n pos t).2 ++ advance n pos L by rfl,
      show prints n pos (t::L) = (process n pos t).1 ++ prints n pos L by rfl,
      total_append,total_append,List.length_append,tally_append]
    omega

def tasks (n : Nat) (pos : Nat → Nat) (L : List Task) : Nat → List Task
  | 0 => L
  | k+1 => advance n pos (tasks n pos L k)

def page (n : Nat) (pos : Nat → Nat) (t : Task) (k : Nat) :=
  prints n pos (tasks n pos [t] k)
def paper (n : Nat) (pos : Nat → Nat) (t : Task) (k : Nat) :=
  (List.range k).flatMap (page n pos t)

structure Live (n : Nat) (H : Rel Nat) (pos : Nat → Nat) (t : Task) (L : List Task) : Prop where
  clean : ∀ r ∈ L, Correct n H pos r ∧ r.1 ⊆ t.1
  work : totalOf weight L ≤ weight t
  positions : totalOf rowsAt L ≤ rowsAt t
  width : L.length ≤ rowsAt t + 1

theorem live (h : Family (Real H pos n)) (a : Correct n H pos t) (k) :
    Live n H pos t (tasks n pos [t] k) := by
  induction k with
  | zero =>
    simp only [tasks]
    refine ⟨fun _ m => (List.mem_singleton.mp m).symm ▸ ⟨a,List.Subset.refl _⟩,?_,?_,?_⟩ <;>
      simp [totalOf]
  | succ k ih =>
    rw [tasks]
    obtain ⟨c,d,e,_⟩ := advancing h (L:=tasks n pos [t] k) (fun _ m => (ih.clean _ m).1)
    refine ⟨?_,Nat.le_trans c ih.work,Nat.le_trans d ih.positions,
      Nat.le_trans e (Nat.le_succ_of_le ih.positions)⟩
    intro r m
    obtain ⟨u,g,b⟩ := List.mem_flatMap.mp m
    obtain ⟨y,z⟩ := ih.clean u g
    obtain ⟨q,j⟩ := y.child h b
    exact ⟨q,fun _ w => z (j w)⟩

theorem Live.load (d : Live n H pos t L) : tally weight L ≤ 2*weight t + 1 := by
  have j : (L.map weight).sum ≤ weight t := d.work
  have m := d.width
  unfold rowsAt at m
  unfold weight at j ⊢
  unfold tally
  omega

theorem page_bound (h : Family (Real H pos n)) (a : Correct n H pos t) (k) :
    tally need (page n pos t k) ≤ 6*rowsAt t := by
  have d := live h a k
  have r := advancing h (L:=tasks n pos [t] k) (fun _ m => (d.clean _ m).1)
  exact Nat.le_trans r.2.2.2 (Nat.mul_le_mul_left _ d.positions)

theorem paper_bound (h : Family (Real H pos n)) (a : Correct n H pos t) (k) :
    tally need (paper n pos t k) ≤ k*(6*rowsAt t) := by
  induction k with
  | zero => simp [paper,tally_nil]
  | succ k ih =>
    rw [paper,List.range_succ,List.flatMap_append,List.flatMap_singleton,tally_append,Nat.succ_mul]
    exact Nat.add_le_add ih (page_bound h a k)

end Reach.Sweeps
