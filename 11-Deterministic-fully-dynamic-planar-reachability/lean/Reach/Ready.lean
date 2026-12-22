module
public import Reach.RowPlan

@[expose] public section

/-! The local theorem used at a recursion node. Both tapes
are computed, with no recursive choices left unspecified. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

structure Ready (n : Nat) (H : Rel Nat) (pos : Nat → Nat) (v : List Nat)
    (l : List Arc) (o : Plan) : Prop where
  earlier : Ordered n o.r
  later : Ordered n o.s
  left : Agrees H pos o.r o.left
  right : Agrees H pos o.s o.right
  tight : o.r.length ≤ v.length - v.length/4
  short : o.s.length ≤ v.length - v.length/4
  charge : o.left.length+o.r.length+(o.right.length+o.s.length) ≤ l.length+v.length
  localCost : localFee l pos n v o ≤ 100*(l.length+v.length)
  attach : ∀ t w, Represents n H pos o.r t → Represents n H pos o.s w →
    Represents n H pos v ([o.c,o.d]++t++w)

theorem ready (h : Family (Real H pos n)) (g : Agrees H pos v l) (q : Ordered n v)
    (big : 4 ≤ v.length) : Ready n H pos v l (prepare l pos n v) := by
  let o := prepare l pos n v
  let t := o.decision
  let P := line H pos v t.p
  let Q := line H pos v t.q
  obtain ⟨d,e,m⟩ := balanced h g q
  have c : Printed H pos n v P o.c := written h g q d
  have f : Printed H pos n v Q o.d := written h g q e
  have r : o.r = pick v (via v P Q (Inside t.a t.b)) :=
    child_eq q c f (inner t) _ (inside t)
  have s : o.s = pick v (via v P Q (Outside t.a t.b)) :=
    child_eq q c f (outer t) _ (outside t)
  obtain ⟨x,y,z,w⟩ := split_size q g m r s
  have time : localFee l pos n v o ≤ 100*(l.length+v.length) :=
    local_cost _ _ q big (by rw [c.members]; exact no_more _ _)
      (by rw [f.members]; exact no_more _ _) z
  have combined : o.left.length+o.right.length ≤ l.length := w
  have subset (M : Row) : pick v M ⊆ v := fun _ u => ((picked _ _).mp u).1
  change Ready _ _ _ _ _ o
  refine ⟨r.symm ▸ q.pick _,s.symm ▸ q.pick _,g.restrict (by rw [r]; exact subset _),
    g.restrict (by rw [s]; exact subset _),x,y,by omega,time,?_⟩
  intro a b u l
  rw [r] at u
  rw [s] at l
  exact Same.step q big m c f u l

end Reach.Brush
