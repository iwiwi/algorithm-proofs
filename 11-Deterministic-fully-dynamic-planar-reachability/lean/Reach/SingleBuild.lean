module
public import Reach.Ready

@[expose] public section

/-! An executable recursion for the single-circle table theorem.
A result is a difference list, avoiding a repeated copy of output
from the left recursion. Every leaf and both children are charged. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def build (n : Nat) (pos : Nat → Nat) : Nat → List Arc → List Nat → Table → Table
  | 0, _, _, t => t
  | k+1, l, v, t =>
    if v.length < 4 then base l pos v ++ t
    else
      let o := prepare l pos n v
      o.c :: o.d :: build n pos k o.left o.r (build n pos k o.right o.s t)

def measure (n : Nat) (pos : Nat → Nat) : Nat → List Arc → List Nat → Nat
  | 0, _, _ => 0
  | k+1, l, v =>
    if v.length < 4 then smallFee l pos v
    else
      let o := prepare l pos n v
      localFee l pos n v o + measure n pos k o.left o.r + measure n pos k o.right o.s

theorem recursive (h : Family (Real H pos n)) (g : Agrees H pos v l)
    (q : Ordered n v) (fuel : depth v.length < k) :
    Represents n H pos v (build n pos k l v []) ∧
    Scans 100 v.length (l.length+v.length) (measure n pos k l v) ∧
    ∀ t, build n pos k l v t = build n pos k l v [] ++ t := by
  induction k generalizing l v with
  | zero => omega
  | succ k ih =>
    by_cases s : v.length < 4
    · simp only [build,measure,ite_eq_left s,List.append_nil]
      exact ⟨tiny g q s,.finish (small_cost l pos s),fun _ => trivial⟩
    have b : 4 ≤ v.length := Nat.le_of_not_gt s
    let o := prepare l pos n v
    have p : Ready n H pos v l o := ready h g q b
    obtain ⟨a,c,e⟩ := ih p.left p.earlier (by have := decrease b p.tight; omega)
    obtain ⟨r,u,f⟩ := ih p.right p.later (by have := decrease b p.short; omega)
    have eq (t : Table) :
        build n pos (k+1) l v t =
          ([o.c,o.d]++build n pos k o.left o.r []++build n pos k o.right o.s [])++t := by
      rw [build,ite_eq_right s]
      change o.c::o.d::build n pos k o.left o.r (build n pos k o.right o.s t) = _
      rw [e,f t]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [eq [],List.append_nil,measure,ite_eq_right s]
    exact ⟨p.attach _ _ a r,.split b p.tight p.short p.charge p.localCost c u,eq⟩

end Reach.Brush
