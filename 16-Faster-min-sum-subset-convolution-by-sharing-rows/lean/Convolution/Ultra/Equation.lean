module

public import Convolution.Pivot.Budget

@[expose] public section
set_option autoImplicit false

/-! Columns number the constant one, the radix, and the two tables.
An equation uses only two cuts and one predicted difference. -/

namespace MSSC.Ultra

open Heavy Pivot

abbrev Eqn := Item × Item × Int
def count (n : Nat) := 2+2^n+2^n
def unit (k : Nat) : Vec := fun j => if j=k then 1 else 0
def atom (n : Nat) (a : Item) : Vec := fun j =>
  unit (2+ordinal a.left) j + unit (2+2^n+ordinal a.right) j + a.flag*unit 1 j
def form (n : Nat) (e : Eqn) : Vec := fun j =>
  atom n e.1 j - atom n e.2.1 j - e.2.2*unit 0 j

def lookup (n : Nat) (f : Table) (j : Nat) :=
  total (cube n) fun s => if j=ordinal s then f s else 0
def values (q : Digit) : Vec := fun j =>
  if j=0 then 1 else if j=1 then (2:Int)^q.w else
  if j < 2+2^q.n then lookup q.n q.X (j-2)
  else lookup q.n q.Y (j-(2+2^q.n))

def check (q : Digit) (e : Eqn) := q.val e.1 - q.val e.2.1 = e.2.2
def valid (n : Nat) (e : Eqn) := ∃ s ∈ cube n,
    Eligible s e.1 ∧ Eligible s e.2.1 ∧ e.2.2.natAbs ≤ 1

variable {q : Digit} {n j : Nat} {s : Mask} {a : Item} {e : Eqn}

theorem unit_value (h : j < n) (x : Vec) : Pivot.dot n (unit j) x = x j := by
  rw [Pivot.dot,total_single List.nodup_range (List.mem_range.mpr h)]
  · simp [unit]
  · intro i _ hi; simp [unit,hi]

theorem lookup_exact (h : s ∈ cube n) (f : Table) :
    lookup n f (ordinal s) = f s := by
  rw [lookup,total_single (nodup_cube _) h]
  · simp
  · intro t ht hn
    have e : ordinal s ≠ ordinal t :=
      fun g => hn (ordinal_inj ((mem_cube.mp h).trans (mem_cube.mp ht).symm) g).symm
    simp [e]

theorem fits (h : s ∈ cube n) : ordinal s < 2^n := by
  simpa [mem_cube.mp h] using ordinal_lt s

theorem atom_value (hs : s ∈ cube q.n) (ha : Eligible s a) :
    Pivot.dot (count q.n) (atom q.n a) (values q) = q.val a := by
  obtain ⟨h,g⟩ := sides hs ha
  have l := fits h
  have r := fits g
  unfold atom
  rw [dot_add,dot_add,dot_mul,unit_value (by unfold count; omega),
    unit_value (by unfold count; omega),unit_value (by unfold count; omega)]
  unfold values Digit.val
  simp [
    show 2+ordinal a.left ≠ 1 by omega,show 2+ordinal a.left < 2+2^q.n by omega,
    show 2+2^q.n+ordinal a.right ≠ 1 by omega,
    show ¬ 2+2^q.n+ordinal a.right < 2+2^q.n by omega,lookup_exact h,lookup_exact g]

theorem form_value (h : valid q.n e) :
    Pivot.dot (count q.n) (form q.n e) (values q) = 0 ↔ check q e := by
  obtain ⟨s,hs,ha,hb,_⟩ := h
  unfold form check
  rw [dot_sub,dot_sub,dot_mul,atom_value hs ha,atom_value hs hb,unit_value (j:=0) (n:=count q.n) (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))]
  have e0 : values q 0 = 1 := by simp [values]
  rw [e0,Int.mul_one]
  omega

theorem atom_bound (ha : Eligible s a) (n i : Nat) :
    0 ≤ atom n a i ∧ atom n a i ≤ 3 := by
  unfold atom unit
  rcases ha.2 with h|h <;> rw [h] <;> repeat' split
  all_goals omega

theorem form_bound (h : valid n e) : bounded (count n) 8 (form n e) := by
  obtain ⟨s,_,ha,hb,hc⟩ := h
  intro i _
  have := atom_bound ha n i
  have := atom_bound hb n i
  unfold form unit
  split <;> omega

end MSSC.Ultra
