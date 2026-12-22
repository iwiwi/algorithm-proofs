module
public import Reach.CollectLists

@[expose] public section

/-! Breadth-first invariants. The amount of graph data and the number of positions are separately nonincreasing. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
variable {L M : List Task} {t r : Task} {U : List Bundle}

def Correct (n : Nat) (H : Rel Nat) (pos : Nat → Nat) (t : Task) :=
  Ordered n t.2 ∧ Agrees H pos t.2 t.1
def rowsAt (t : Task) := t.2.length
def totalOf {X : Type} (f : X → Nat) (L : List X) := (L.map f).sum
def need (b : Bundle) := b.1.length + b.2.2.length

theorem total_append {X : Type} (f : X → Nat) (a b : List X) :
    totalOf f (a ++ b) = totalOf f a + totalOf f b := by
  induction a with
  | nil => simp [totalOf]
  | cons x a ih =>
    simp only [totalOf,List.map_cons,List.cons_append,List.sum_cons] at ih ⊢
    omega

def advance (n : Nat) (pos : Nat → Nat) (L : List Task) :=
  L.flatMap (fun t => (process n pos t).2)
def prints (n : Nat) (pos : Nat → Nat) (L : List Task) :=
  L.flatMap (fun t => (process n pos t).1)

theorem Correct.child (h : Family (Real H pos n)) (a : Correct n H pos t)
    (b : r ∈ (process n pos t).2) : Correct n H pos r ∧ r.1 ⊆ t.1 := by
  rw [process] at b
  split at b
  · contradiction
  rename_i big
  have q := ready h a.2 a.1 (Nat.le_of_not_gt big)
  rcases List.mem_cons.mp b with e|e
  · subst r; exact ⟨⟨q.earlier,q.left⟩,fun _ m => (List.mem_filter.mp m).1⟩
  obtain rfl := List.mem_singleton.mp e
  exact ⟨⟨q.later,q.right⟩,fun _ m => (List.mem_filter.mp m).1⟩

theorem Correct.charged (h : Family (Real H pos n)) (a : Correct n H pos t) :
    totalOf weight (process n pos t).2 ≤ weight t := by
  rw [process]
  split
  · exact Nat.zero_le _
  rename_i big
  have q := ready h a.2 a.1 (Nat.le_of_not_gt big)
  simp only [expand,totalOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact q.charge

theorem smaller_task (n pos t) :
    totalOf rowsAt (process n pos t).2 ≤ rowsAt t ∧
    (process n pos t).2.length ≤ rowsAt t := by
  rw [process]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  rename_i big
  constructor
  · simp only [expand,totalOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    let o := prepare t.1 pos n t.2
    change (child t.2 o.c o.d (inner o.decision)).length +
      (child t.2 o.c o.d (outer o.decision)).length ≤ t.2.length
    simp only [child,List.length_map]
    conv => rhs; rw [←List.length_range (n:=t.2.length)]
    apply two_sides
    intro i x y
    simp only [Bool.and_eq_true,inner,outer,decide_eq_true_eq] at x y
    omega
  change 2 ≤ t.2.length
  omega

theorem paper_cost (n pos t) :
    tally need (process n pos t).1 ≤ 6*rowsAt t := by
  rw [process]
  split
  · rename_i len
    have z (v : List Nat) :
        tally need ((v.map (single t.1 pos t.2)).map (bundle t.2)) ≤ 5*v.length := by
      induction v with
      | nil => exact Nat.zero_le _
      | cons i v ih =>
        rw [List.map_cons,List.map_cons,tally_cons,List.length_cons]
        have e : need (bundle t.2 (single t.1 pos t.2 i)) = 1+t.2.length := by
          simp [need,bundle,Brush.single]
        omega
    have := z t.2
    exact Nat.le_trans this (by unfold rowsAt; omega)
  rename_i big
  let o := prepare t.1 pos n t.2
  have x : o.c.cells.length ≤ t.2.length := emit_length ..
  have y : o.d.cells.length ≤ t.2.length := emit_length ..
  change tally need [bundle t.2 o.c,bundle t.2 o.d] ≤ _
  simp only [tally_cons,tally_nil,need,bundle,List.length_map,rowsAt]
  omega

end Reach.Sweeps
