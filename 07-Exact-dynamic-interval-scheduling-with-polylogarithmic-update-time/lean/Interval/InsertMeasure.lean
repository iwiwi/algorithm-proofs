module

public import Interval.MedianMeasure
public import Interval.Refresh

@[expose] public section

namespace Interval.OrderedKeys.Tree

variable {τ : Domain}

/-- The sorted list insertion scans at most length+1 cells, then
length is measured on the resulting list before computing medians. -/
def rebuildTicks (t : Tree τ) (x : Token τ) : Nat :=
  let old := t.elements
  let xs := inject x old
  3 + t.flatTicks + (old.length+1) + xs.length + medianTicks xs.length xs

def insertTicks (x : Token τ) : (Tree τ) → Nat
  | .empty => 1
  | .node n y l r =>
    1 + if x < y then
      if 4*(l.size+1) > 3*(n+1) then rebuildTicks (.node n y l r) x
      else insertTicks x l
    else
      if 4*(r.size+1) > 3*(n+1) then rebuildTicks (.node n y l r) x
      else insertTicks x r

variable {d : Nat} {t : Tree τ} {x : Token τ}

theorem rebuild_le (b : t.balanced) (short : t.height ≤ d)
    (res : (t.rebuild x).tree.height ≤ d) :
    t.rebuildTicks x ≤ 16*(d+1)*(1+(t.rebuild x).moved.length) := by
  let xs := inject x t.elements
  have enum := flat_le b short
  have med := median_le (d := xs.length) (xs := xs) (Nat.le_refl _) res
  have len : xs.length = t.size+1 := by
    rw [← b.length]
    exact (inject_perm _ _).length_eq
  rw [len] at med
  change 3 + t.flatTicks + (t.elements.length+1) + xs.length + medianTicks xs.length xs ≤
    16*(d+1)*(1+t.elements.length)
  rw [len, b.length]
  rw [Nat.mul_succ (6*d), Nat.mul_assoc] at med
  rw [Nat.add_mul] at enum
  rw [Nat.mul_add (16*(d+1)), Nat.mul_one, Nat.mul_assoc 16 (d+1), Nat.succ_mul d]
  omega

theorem insert_le (b : t.balanced) (short : t.height ≤ d)
    (res : (t.insert x).tree.height ≤ d) :
    t.insertTicks x ≤ 1+t.height+16*(d+1)*(1+(t.insert x).moved.length) := by
  induction t with
  | empty =>
    rw [insertTicks, height]
    omega
  | node n y l r il ir =>
    have ht := short
    rw [height] at ht
    simp only [insertTicks, insert, height] at res ⊢
    split at res
    next lt =>
      rw [ite_eq_left lt, ite_eq_left lt]
      split at res
      next big =>
        rw [ite_eq_left big, ite_eq_left big]
        have := rebuild_le b short res
        omega
      next ok =>
        rw [ite_eq_right ok, ite_eq_right ok]
        simp only [fork, height] at res ⊢
        have := il b.2.2.2.1 (by omega) (by omega)
        omega
    next ge =>
      rw [ite_eq_right ge, ite_eq_right ge]
      split at res
      next big =>
        rw [ite_eq_left big, ite_eq_left big]
        have := rebuild_le b short res
        omega
      next ok =>
        rw [ite_eq_right ok, ite_eq_right ok]
        simp only [fork, height] at res ⊢
        have := ir b.2.2.2.2 (by omega) (by omega)
        omega

end Interval.OrderedKeys.Tree

namespace Interval.OrderedKeys.Meter

variable {τ : Domain}

def growTicks (t : Tree τ) (i : Job τ.T) : Nat :=
  let f := t.insert (start i)
  2 + t.insertTicks (start i) + f.tree.insertTicks (finish i) + f.moved.length

theorem grow_le {t : Tree τ} {i : Job τ.T} {d : Nat} (b : t.balanced) (o : t.ordered)
    (room : t.size+2 < 2^d) :
    growTicks t i ≤ 40*(3*d+1)*(1+(grow t i).moved.length) := by
  have first := Tree.insert_good (start i) b o
  have second := Tree.insert_good (finish i) first.shape first.ord
  have := first.size
  have := second.size
  have ht := b.depth (d := d) (by omega)
  have hl := first.shape.depth (d := d) (by omega)
  have hr := second.shape.depth (d := d) (by omega)
  have l := Tree.insert_le b ht hl
  have r := Tree.insert_le first.shape hl hr
  let a := (t.insert (start i)).moved.length
  let c := ((t.insert (start i)).tree.insert (finish i)).moved.length
  have charge (k : Nat) : 16*(3*d+1)*(1+k) = 16*(3*d+1) + 16*(3*d*k+k) := by grind
  rw [charge] at l r
  simp only [growTicks, grow, List.length_append]
  change _ ≤ 40*(3*d+1)*(1+(a+c))
  rw [show 40*(3*d+1)*(1+(a+c)) =
    40*(3*d+1)+40*(3*d*a+a)+40*(3*d*c+c) by grind]
  unfold a c
  omega

end Interval.OrderedKeys.Meter
