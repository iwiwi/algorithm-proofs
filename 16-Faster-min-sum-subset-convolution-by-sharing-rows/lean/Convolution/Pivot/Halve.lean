module

public import Convolution.Pivot.Stack

@[expose] public section
set_option autoImplicit false

/-! Stop on an odd coordinate. If none is found, halve the
cleared row. A row may be certified redundant after a fixed
quadratic number of such iterations. -/

namespace MSSC.Pivot

def oddSlots (m : Nat) (v : Vec) := (List.range m).filter fun j => decide (v j % 2 ≠ 0)

def half (v : Vec) : Vec := fun i => v i / 2

def next (m : Nat) (b : Basis) (v : Vec) :=
  let y := clear v b
  if (oddSlots m y).isEmpty then half y else v

def point (m : Nat) (b : Basis) (v : Vec) : Nat → Vec
  | 0 => v
  | j+1 => next m b (point m b v j)

def last (m : Nat) (b : Basis) (v : Vec) := clear (point m b v (rounds m)) b

variable {m j : Nat} {b : Basis} {v z x : Vec}

theorem empty_iff : (oddSlots m v).isEmpty = true ↔ ∀ i < m, v i % 2 = 0 := by
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro e
    have h₁ : i ∈ oddSlots m v := List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true e⟩
    simp [List.isEmpty_iff.mp h] at h₁
  · intro h
    apply List.isEmpty_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have u := List.mem_filter.mp hi
    exact (of_decide_eq_true u.2) (h _ (List.mem_range.mp u.1))

theorem slot_valid (h : (oddSlots m v).isEmpty = false) :
    (oddSlots m v).headD 0 < m ∧ v ((oddSlots m v).headD 0) % 2 ≠ 0 := by
  have h₁ : (oddSlots m v).headD 0 ∈ oddSlots m v := by
    cases e : oddSlots m v <;> simp_all
  obtain ⟨u,g⟩ := List.mem_filter.mp h₁
  exact ⟨List.mem_range.mp u,of_decide_eq_true g⟩

theorem point_bound (h : Good m b) (hv : bounded m 8 v) (j : Nat) :
    bounded m (limit b.length) (point m b v j) := by
  induction j with
  | zero =>
    intro i hi
    exact Nat.le_trans (hv i hi) (Nat.le_trans (Nat.le_add_right ..) (h.total_size hi))
  | succ j ih =>
    intro i hi
    have hp := h.total_size hi
    have hv' := ih i hi
    have hc := clear_bound (point m b v j) b i
    simp only [point,next]
    split
    · unfold half
      omega
    · exact hv'

theorem last_bound (h : Good m b) (hv : bounded m 8 v) :
    bounded m (2*limit b.length) (last m b v) := by
  intro i hi
  apply Nat.le_trans (clear_bound ..)
  have := h.total_size hi
  have := point_bound h hv (rounds m) i hi
  omega

theorem divides (h : Good m b) (e : (oddSlots m (clear v b)).isEmpty = true) :
    liftable m b v 2 (half (clear v b)) := by
  obtain ⟨c,hc⟩ := h.removed v
  refine ⟨c,fun i hi => ?_⟩
  have := empty_iff.mp e i hi
  rw [hc _ hi,half]
  omega

theorem full (h : Good m b) (e : (oddSlots m (clear (point m b v j) b)).isEmpty = true) :
    liftable m b v (2^j) (point m b v j) := by
  induction j with
  | zero => simpa only [Int.pow_zero,point] using liftable.ident m b v
  | succ j ih =>
    by_cases f : (oddSlots m (clear (point m b v j) b)).isEmpty = true
    · rw [point,next,ite_eq_left f,Int.pow_succ]
      exact (ih f).trans (divides h f)
    · rw [point,next,ite_eq_right f] at e
      exact False.elim (f e)

theorem redundant (h : Good m b) (hv : bounded m 8 v)
    (e : (oddSlots m (last m b v)).isEmpty = true) (hx : zeros m b x) :
    dot m v x = 0 :=
  vanish (full h e) (fun i hi => Nat.le_trans (Nat.add_le_add_right (hv i hi) _)
    (Nat.le_trans (h.total_size hi) (limit_mono h.length))) hx

theorem advance_zero (h : Good m b) (hx : zeros m b x) (hv : dot m v x = 0) :
    dot m (next m b v) x = 0 := by
  simp only [next]
  split
  · rename_i e
    have hr := (divides h e).scale hx
    omega
  · exact hv

theorem last_zero (h : Good m b) (hx : zeros m b x) (hv : dot m v x = 0) :
    dot m (last m b v) x = 0 := by
  have e (j : Nat) : dot m (point m b v j) x = 0 := by
    induction j with
    | zero => exact hv
    | succ j ih => exact advance_zero h hx ih
  have he := e (rounds m)
  rw [(h.removed _).scale hx,Int.one_mul] at he
  exact he

end MSSC.Pivot
