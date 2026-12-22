module
public import Planar.SUnroll

@[expose] public section

namespace Planar.SCPU
open Cell

namespace Trie

def parent (k : Nat) := (k-1)/2
def right (k : Nat) := decide (k%2 = 0)
def depth (k : Nat) := (k+1).log2

theorem smaller {k} (p : k ≠ 0) : parent k < k := by unfold parent;omega

theorem drop {k} (p : k ≠ 0) : depth (parent k) < depth k := by
  unfold depth
  have h := Nat.log2_self_le (show parent k+1 ≠ 0 by omega)
  have a := Nat.mul_le_mul_right 2 h
  apply (Nat.le_log2 (show k+1 ≠ 0 by omega)).mpr
  rw [Nat.pow_succ]
  unfold parent at *
  omega

theorem unique {k j} (p : k ≠ 0) (q : j ≠ 0) (u : parent k = parent j)
    (v : right k = right j) : k = j := by
  have h := Bool.eq_iff_iff.mp v
  simp only [right,decide_eq_true_eq] at h
  unfold parent at *
  omega

def child (t : Cell) (k : Nat) := if right k then t.tail.tail else t.tail.head
def replace (t : Cell) (k : Nat) (v : Cell) : Cell :=
  .pair t.head (if right k then .pair t.tail.head v else .pair v t.tail.tail)

def get (t : Cell) (k : Nat) : Cell :=
  if _h : k=0 then t.head else get (child t k) (parent k)
termination_by k
decreasing_by exact smaller _h

def set (t : Cell) (k : Nat) (v : Cell) : Cell :=
  if _h : k=0 then .pair v t.tail else
    replace t k (set (child t k) (parent k) v)
termination_by k
decreasing_by exact smaller _h

@[simp] theorem get_zero (t : Cell) : get t 0 = t.head := by rw [get, dite_eq_left rfl]
@[simp] theorem set_zero (t v : Cell) : set t 0 v = .pair v t.tail := by rw [set, dite_eq_left rfl]

theorem get_ne {k} (p : k ≠ 0) (t : Cell) :
    get t k = get (child t k) (parent k) := by rw [get,dite_eq_right p]

theorem set_ne {k} (p : k ≠ 0) (t v : Cell) :
    set t k v = replace t k (set (child t k) (parent k) v) := by rw [set,dite_eq_right p]

@[simp] theorem get_nil (k : Nat) : get nil k = nil := by
  by_cases z : k = 0
  · simp [z]
  rw [get_ne z,show child nil k = nil by simp [child]]
  exact get_nil _
termination_by k
decreasing_by exact smaller z

theorem child_replace (t v : Cell) (i j : Nat) :
    child (replace t i v) j = if right i = right j then v else child t j := by
  unfold child replace
  cases right i <;> cases right j <;> rfl

theorem read_write (t : Cell) (k : Nat) (v : Cell) (j : Nat) :
    get (set t k v) j = if j = k then v else get t j := by
  by_cases q : k = 0
  · subst k
    by_cases p : j = 0
    · simp [p]
    · simp [set_zero,get_ne p,child,p]
  by_cases p : j = 0
  · simp [p,set_ne q,replace,Ne.symm q]
  rw [set_ne q,get_ne p,get_ne (t:=t) p,child_replace]
  by_cases eq : right k = right j
  · rw [ite_eq_left eq,read_write]
    have same : parent j = parent k ↔ j = k :=
      ⟨fun e => unique p q e eq.symm,fun e => by rw [e]⟩
    by_cases z : j = k
    · rw [ite_eq_left z,ite_eq_left (same.mpr z)]
    · rw [ite_eq_right z,ite_eq_right (fun h => z (same.mp h)),child,child,eq]
  · rw [ite_eq_right eq,ite_eq_right (by intro e;subst j;contradiction)]
termination_by k
decreasing_by exact smaller q

end Trie
end Planar.SCPU
