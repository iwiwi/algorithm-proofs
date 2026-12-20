module

public import Interval.RootMeasure

@[expose] public section

/-!
Packing across the spatial tree. The quantity u at each nonterminal
node bounds the number of distinct output times. It cannot decrease on
descent within the pruned tree. At exits we may set u to four times
the subtree population. The a quantities are arbitrary additive loads.
-/
namespace Interval.Retention

variable {a b m n u v w : Nat}

theorem small_share (few : 256*a ≤ a+b) (balanced : 4*n ≤ 3*(m+n)) :
    16*(mass (a*m)+mass (b*n)) ≤ 15*(mass ((a+b)*(m+n))+1) := by
  have lhs : 16*mass (a*m) ≤ 1*(mass ((a+b)*(m+n))+1) := by
    apply scale_ratio
    rw [Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul few (Nat.le_add_right _ _)
  have rhs : 8*mass (b*n) ≤ 7*(mass ((a+b)*(m+n))+1) := by
    apply scale_ratio
    rw [Nat.mul_left_comm (8*8), Nat.mul_left_comm (7*7)]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (by omega)
  omega

theorem shared (big : a+b ≤ 256*a) (other : a+b ≤ 256*b)
    (left : u ≤ v) (right : u ≤ w) :
    33*mass ((a+b)*u) ≤ 32*(mass (a*v)+mass (b*w))+64 := by
  have ha : 1*mass ((a+b)*u) ≤ 16*(mass (a*v)+1) := by
    apply scale_ratio
    rw [Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul big left
  have hb : 1*mass ((a+b)*u) ≤ 16*(mass (b*w)+1) := by
    apply scale_ratio
    rw [Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul other right
  have h : mass ((a+b)*u) ≤ mass (a*v+b*w) := by
    rw [Nat.add_mul]
    exact mono (Nat.add_le_add (Nat.mul_le_mul_left _ left) (Nat.mul_le_mul_left _ right))
  rcases Nat.le_total (mass (a*v)) (mass (b*w)) with le|le
  · have := unequal _ _ le
    omega
  · have := unequal _ _ le
    rw [Nat.add_comm (a*v)] at h
    omega

/-- The two nonnegative continuous differences in the proof are
accounted for jointly, allowing the rounding error of the second. -/
theorem fork (slot : u ≤ m+n) (left : u ≤ v) (right : u ≤ w)
    (bl : 4*m ≤ 3*(m+n)) (br : 4*n ≤ 3*(m+n)) :
    65*mass ((a+b)*u) + 64*(mass (a*(4*m))+mass (b*(4*n))) ≤
      64*mass ((a+b)*(4*m+4*n)) + 64*(mass (a*v)+mass (b*w)) := by
  have c := cauchy a b (4*m) (4*n)
  by_cases pos : (a+b)*u = 0
  · rw [pos, show mass 0 = 0 from rfl]
    omega
  have large : 256 ≤ mass ((a+b)*u) := below (by omega)
  have le := mono (Nat.mul_le_mul_left (a+b) (show u ≤ 4*m+4*n by omega))
  have sum : mass ((a+b)*u) ≤ mass (a*v)+mass (b*w)+1 := by
    rw [Nat.add_mul]
    exact Nat.le_trans (mono (Nat.add_le_add
      (Nat.mul_le_mul_left _ left) (Nat.mul_le_mul_left _ right))) (sum_near _ _)
  by_cases sa : 256*a ≤ a+b
  · have := small_share sa (show 4*(4*n) ≤ 3*(4*m+4*n) by omega)
    omega
  by_cases sb : 256*b ≤ b+a
  · have h := small_share sb (show 4*(4*m) ≤ 3*(4*n+4*m) by omega)
    rw [Nat.add_comm (4*n) (4*m), Nat.add_comm b a] at h
    omega
  have := shared (a := a) (b := b) (by omega) (by omega) left right
  omega

/-- The full tree of relevant nodes, stopped on entering a low
region. The fifth index is the sum of smaller loads at internal
vertices, the fourth one pays for bulk copying as well. -/
inductive Region : (leaves anchors outputs copy records : Nat) → Prop
  | low (m a : Nat) : Region m a (4*m) 0 0
  | high {m n a b u v w x y k l : Nat} :
      Region m a v x k → Region n b w y l →
      u ≤ m+n → u ≤ v → u ≤ w →
      4*m ≤ 3*(m+n) → 4*n ≤ 3*(m+n) →
      Region (m+n) (a+b) u (x+y+mass ((a+b)*u)) (k+l+min (a+b) u)

theorem Region.packed {x k : Nat} (r : Region m a u x k) :
    256*k ≤ x ∧ x + 64*mass (a*u) ≤ 64*mass (a*(4*m)) := by
  induction r with
  | low m a => exact ⟨Nat.le_refl _, by omega⟩
  | @high m n a b u v w x y k l ltree rtree slot left right bl br ih1 ih2 =>
    have h := fork (a := a) (b := b) slot left right bl br
    have mark := scale_min (a+b) u
    constructor
    · omega
    · rw [Nat.mul_add 4]
      omega

end Interval.Retention
