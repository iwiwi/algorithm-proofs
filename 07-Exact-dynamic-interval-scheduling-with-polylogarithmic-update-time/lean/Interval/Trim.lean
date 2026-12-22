module

public import Interval.Joining

@[expose] public section

/-!
A split follows one path. On the return path the height differences
for joins telescope. The result can have the height of its source.
-/
namespace Interval.Direct.Rope

variable {τ : Domain}

def before (y : Point τ) : Rope τ → Made τ
  | .run t => ⟨.run t,1⟩
  | .node _ _ _ k l r =>
    if y.lt k then
      let u := before y l
      ⟨u.tree,1+u.steps⟩
    else if k.lt y then
      let u := before y r
      let v := join k l u.tree
      ⟨v.tree,1+u.steps+v.steps⟩
    else ⟨l,1⟩

def after (y : Point τ) : Rope τ → Made τ
  | .run t => ⟨.run t,1⟩
  | .node _ _ _ k l r =>
    if k.lt y then
      let u := after y r
      ⟨u.tree,1+u.steps⟩
    else if y.lt k then
      let u := after y l
      let v := join k u.tree r
      ⟨v.tree,1+u.steps+v.steps⟩
    else ⟨r,1⟩

def glue (k : Point τ) (l r : Rope τ) : Made τ :=
  let u := before k l
  let v := after k r
  let w := join k u.tree v.tree
  ⟨w.tree, u.steps+v.steps+w.steps⟩

structure Trimmed (X : Times τ) (F : Picture) (a b : Nat)
    (t : Rope τ) (z : Made τ) : Prop where
  ok : Shows X F a b z.tree
  short : z.tree.height ≤ t.height
  cost : z.steps ≤ 1 + 3*t.height + z.tree.height

variable {X : Times τ} {F G : Picture} {a b : Nat} {l r t : Rope τ} {y : Point τ}

theorem before_ok (key : y.Low X) (s : Shows X F a b t)
    (ay : a < y.val X) (yb : y.val X < b) : Trimmed X F a (y.val X) t (before y t) := by
  induction s with
  | run _ safe same =>
    exact ⟨.run ay safe fun x ax xy => same _ ax (Nat.lt_trans xy yb), Nat.le_refl _, by
      simp [before, height]⟩
  | @fork a b k l r low L R bal il ir =>
    simp only [fork, before, Point.lt_iff key.ok low.ok, Point.lt_iff low.ok key.ok]
    split
    next h =>
      obtain ⟨showL, hl, cost⟩ := il ay h
      exact ⟨showL, by simp only [height_node]; omega, by simp only [height_node]; omega⟩
    split
    next h =>
      obtain ⟨showR, hr, cost⟩ := ir h yb
      obtain ⟨showG, lo, hi, work⟩ := join_ok low L showR
      refine ⟨showG, ?_, ?_⟩ <;> simp only [height_node] <;> omega
    have eq : y.val X = k.val X := by omega
    rw [eq]
    exact ⟨L, by simp only [height_node]; omega, by simp only [height_node]; omega⟩

theorem after_ok (key : y.Low X) (s : Shows X F a b t)
    (ay : a < y.val X) (yb : y.val X < b) : Trimmed X F (y.val X) b t (after y t) := by
  induction s with
  | run _ safe same =>
    exact ⟨.run yb safe fun x yx xb =>
      same _ (Nat.le_trans (Nat.le_of_lt ay) yx) xb, Nat.le_refl _, by simp [after, height]⟩
  | @fork a b k l r low L R bal il ir =>
    simp only [fork, after, Point.lt_iff key.ok low.ok, Point.lt_iff low.ok key.ok]
    split
    next h =>
      obtain ⟨showR, hr, cost⟩ := ir h yb
      exact ⟨showR, by simp only [height_node]; omega, by simp only [height_node]; omega⟩
    split
    next h =>
      obtain ⟨showL, hl, cost⟩ := il ay h
      obtain ⟨showG, lo, hi, work⟩ := join_ok low showL R
      refine ⟨showG, ?_, ?_⟩ <;> simp only [height_node] <;> omega
    have eq : y.val X = k.val X := by omega
    rw [eq]
    exact ⟨R, by simp only [height_node]; omega, by simp only [height_node]; omega⟩

def blend (k : Nat) (F G : Picture) : Picture := fun x => if x < k then F x else G x

theorem glue_ok (key : y.Low X) (left : Shows X F a b l) (right : Shows X G a b r)
    (ay : a < y.val X) (yb : y.val X < b) :
    Shows X (blend (y.val X) F G) a b (glue y l r).tree ∧
      (glue y l r).steps ≤ 3 + 5*(l.height+r.height) := by
  obtain ⟨ll, hl, cl⟩ := before_ok key left ay yb
  obtain ⟨rr, hr, cr⟩ := after_ok key right ay yb
  have h := join_ok (F := blend (y.val X) F G) key
    (ll.congr fun x _ xy => by rw [blend, ite_eq_left xy])
    (rr.congr fun x yx _ => by rw [blend, ite_eq_right (Nat.not_lt.mpr yx)])
  have := h.cost
  exact ⟨h.ok, by simp only [glue]; omega⟩

end Interval.Direct.Rope
