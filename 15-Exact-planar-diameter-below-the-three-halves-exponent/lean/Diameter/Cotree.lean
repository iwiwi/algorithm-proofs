module

public import Diameter.DartSum

@[expose] public section

/-!
# The signed test for a complementary-tree edge

Integrate along primal tree paths. Adding the resulting gradient
annihilates the tree darts and leaves all face sums unchanged.
-/

namespace Diameter

open Planar.QCircuit
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f : Nat} {a : A.Tree} {b : (A.mirror face).Tree} {w : D → Int}

/-- Path sum from the root to v. This linear version specifies the value
computed by finding the first vertex of a new color. -/
def treeSum (a : A.Tree) (w : D → Int) [DecidableEq V] (v : V) : Int :=
  if _e : v = a.root then 0 else treeSum a w (a.parent v) - w (a.pick v)
termination_by a.depth v
decreasing_by exact a.less _e

/-- Signed sum on the directed fundamental walk through a dart. -/
def residual (A : Layout V D) (π : V → Int) (w : D → Int) (d : D) : Int :=
  w d + gradient A π d

theorem residual_skew (ok : A.Valid face) (π : V → Int) (skew : Skew A w) :
    Skew A (residual A π w) := by
  intro d
  unfold residual
  rw [skew d,gradient_skew ok π d]
  omega

theorem residual_zero [DecidableEq V] (ok : A.Valid face) (skew : Skew A w)
    {d : D} (onTree : a.on d) : residual A (treeSum a w) w d = 0 := by
  have up (e) (he : a.Up e) : residual A (treeSum a w) w e = 0 := by
    have step : treeSum a w (A.vertex e) =
        treeSum a w (a.parent (A.vertex e)) - w (a.pick (A.vertex e)) := by
      rw [treeSum, dite_eq_right he.1]
    rw [Layout.Tree.parent,he.2] at step
    unfold residual gradient
    omega
  rcases onTree with l | r
  · exact up d l
  · have z := up _ r
    rw [residual_skew ok _ skew] at z
    omega

theorem residual_around (ok : A.Valid face) (I : Index D h)
    (π : V → Int) (w : D → Int) (y : F) :
    around I face (residual A π w) y = around I face w y := by
  unfold residual
  rw [around_plus, around_gradient ok, Int.add_zero]

/-- If a skew function vanishes on the primal tree, its sum over a
dual subtree is supported on the parent dart alone. -/
theorem subtotal (S : A.Sphere face n h f) (pair : Layout.Pair a b)
    (skew : Skew A w) (vanish : ∀ d, a.on d → w d = 0)
    {u : F} (ne : u ≠ b.root) :
    add S.faces.list (fun y => if b.Under u y then around S.darts face w y else 0) =
      w (b.pick u) := by
  rw [around_choice]
  let e := b.pick u
  let part (d : D) := if b.Under u (face d) then w d else 0
  have inside : b.Under u (face e) := by
    have eq : face e = u := b.origin u
    rw [eq]
    exact .self
  have outside : ¬ b.Under u (face (A.rev e)) := b.parent_ne ne
  have cross (d) (h₁ : d ≠ e) (h₂ : d ≠ A.rev e) :
      part d + part (A.rev d) = 0 := by
    unfold part
    rw [skew d]
    rcases pair.cover d with primal|dual
    · simp [vanish d primal]
    have same : b.Under u (face d) = b.Under u (face (A.rev d)) :=
      b.aside dual (fun hit => hit.elim h₁ h₂)
    rw [same]
    split <;> omega
  have both := add_two S.darts (fun d => part d + part (A.rev d))
    (Ne.symm (S.different e)) cross
  have one : part e = w e := ite_eq_left inside
  have zero : part (A.rev e) = 0 := ite_eq_right outside
  rw [add_plus,add_rename S.darts (rev_one S.toValid),S.dual,one,zero] at both
  change add S.darts.list part = w e
  omega

theorem boundary_sum [DecidableEq V] (S : A.Sphere face n h f) (pair : Layout.Pair a b)
    (skew : Skew A w) {u : F} (ne : u ≠ b.root) :
    add S.faces.list (fun y => if b.Under u y then around S.darts face w y else 0) =
      residual A (treeSum a w) w (b.pick u) := by
  rw [←subtotal S pair (residual_skew S.toValid _ skew)
    (fun d onTree => residual_zero S.toValid skew onTree) ne]
  exact sum_ext _ fun y _ => by rw [residual_around S.toValid]

/-- For any unique charged bounded face this is a side oracle. The exterior
charge does not affect a proper subtree. -/
theorem cotree_side [DecidableEq V] (S : A.Sphere face n h f) (pair : Layout.Pair a b)
    (skew : Skew A w) {z : F} (hit : around S.darts face w z ≠ 0)
    (only : ∀ y, y ≠ b.root → y ≠ z → around S.darts face w y = 0)
    {u : F} (ne : u ≠ b.root) :
    b.Under u z ↔ residual A (treeSum a w) w (b.pick u) ≠ 0 := by
  have zero (y) (hy : y ≠ z) :
      (if b.Under u y then around S.darts face w y else 0) = 0 := by
    split
    · rename_i hu
      apply only _ _ hy
      rintro rfl
      have := hu.le
      have := b.zero
      have := b.positive ne
      omega
    · rfl
  rw [←boundary_sum S pair skew ne, sum_single S.faces _ z zero]
  by_cases inside : b.Under u z <;> simp [inside,hit]

end Diameter
