module

public import Convolution.Pivot.Clear

@[expose] public section
set_option autoImplicit false

/-! A fixed point on the stored coordinates remains fixed. After
detecting one, carry its reference through the remaining rounds. -/

namespace MSSC.Pivot

variable {m j : Nat} {b : Basis} {u v : Vec}

theorem same_rows : row m u = row m v ↔ ∀ i < m, u i = v i := by
  constructor
  · intro h i hi
    have he := congrArg (fun a : List Int => a[i]?) h
    simpa [row,List.getElem?_range hi] using he
  · intro h
    exact List.map_congr_left fun _ hi => h _ (List.mem_range.mp hi)

theorem same_clear (h : Good m b) (e : ∀ i < m, u i = v i) :
    ∀ i < m, clear u b i = clear v b i := by
  induction h with
  | empty => exact e
  | push _ hp _ _ _ ih =>
    intro i hi
    simp only [clear,reduce,ih _ hp]
    split
    · exact ih i hi
    · simp only [ih _ hi]

theorem same_next (h : Good m b) (e : row m u = row m v) :
    row m (next m b u) = row m (next m b v) := by
  have he := same_clear h (same_rows.mp e)
  have hc : (oddSlots m (clear u b)).isEmpty = (oddSlots m (clear v b)).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [empty_iff,empty_iff]
    exact ⟨fun g i hi => by rw [← he i hi]; exact g i hi,
      fun g i hi => by rw [he i hi]; exact g i hi⟩
  simp only [next,hc]
  split
  · exact same_rows.mpr fun i hi => by unfold half; rw [he i hi]
  · exact e

def snapshot (m : Nat) (b : Basis) (v : Vec) (j : Nat) :=
  let a := row m (point m b v j)
  let flag := match j with
    | 0 => false
    | t+1 => decide (a = row m (point m b v t))
  (flag,a)

theorem snapshot_snd (m : Nat) (b : Basis) (v : Vec) (j : Nat) :
    (snapshot m b v j).2 = row m (point m b v j) := rfl

theorem snapshot_step (h : Good m b) (v : Vec) (j : Nat) :
    (if (snapshot m b v j).1 then snapshot m b v j
      else (decide (row m (point m b v (j+1)) = row m (point m b v j)),
        row m (point m b v (j+1)))) = snapshot m b v (j+1) := by
  split
  · next ht =>
    cases j with
    | zero => contradiction
    | succ j =>
      have he : row m (point m b v (j+1)) = row m (point m b v j) :=
        of_decide_eq_true ht
      have hs : row m (point m b v (j+1+1)) = row m (point m b v (j+1)) :=
        same_next h he
      apply Prod.ext
      · rw [ht]
        exact (decide_eq_true hs).symm
      · exact hs.symm
  · rfl

end MSSC.Pivot
