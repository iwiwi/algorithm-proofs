module

public import RangeMode.ConcreteSort

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem increasing_identity {n : Nat} (f : Nat → Nat)
    (h : ∀ i, i < n → f i < f (i+1)) (he : f n = n) {k} (hk : k ≤ n) :
    f k = k := by
  have gap : ∀ i d, i+d ≤ n → f i+d ≤ f (i+d) := by
    intro i d
    induction d with
    | zero => exact fun _ => Nat.le_refl _
    | succ d ih =>
      intro h'
      have hh := h (i+d) (by omega)
      have hi := ih (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc]
      omega
  have hh := gap k (n-k) (by omega)
  rw [Nat.add_sub_of_le hk,he] at hh
  have hl := gap 0 k (by omega)
  rw [Nat.zero_add] at hl
  omega

theorem cell_lt {A : List Nat} {i j}
    (hi : i < A.length) (h : Before (Positions.key A) i j) : Positions.cell A i < Positions.cell A j := by
  rcases h with h | ⟨h,hij⟩
  · have ht := Positions.ordered A h
    have hx := Positions.ord_lt hi
    unfold Positions.cell
    omega
  · have ht := Positions.count_diff A (Positions.key A i) (show i+1 ≤ j by omega)
    rw [Positions.step hi,ite_eq_left rfl] at ht
    unfold Positions.cell Positions.ord
    rw [← h]
    omega

theorem Sorted.cell {A xs m} (s : Sorted A xs m) {k} (hk : k < xs.length) :
    Positions.cell A xs[k] = k := by
  let f := fun i => if h : i < xs.length then Positions.cell A xs[i] else xs.length
  have step : ∀ i, i < xs.length → f i < f (i+1) := by
    intro i hi
    have hb := s.bound (List.getElem_mem hi)
    dsimp only [f]
    rw [dite_eq_left hi]
    split
    · rename_i hj
      exact cell_lt hb (List.pairwise_iff_getElem.mp s.lt i _ hi hj (Nat.lt_succ_self _))
    · rw [s.len]
      exact (Positions.scatter hb).1
  have ht := increasing_identity f step (by simp [f]) (Nat.le_of_lt hk)
  simpa [f,hk] using ht

theorem Sorted.address {A xs m} (s : Sorted A xs m) {i} (hi : i < A.length) :
    ∃ k, ∃ h : k < xs.length, xs[k] = i ∧ Positions.cell A i = k := by
  obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp (s.perm.mem_iff.mpr (List.mem_range.mpr hi))
  exact ⟨k,hk,h,by rw [← h]; exact s.cell hk⟩

theorem Sorted.key_range {A xs m} (s : Sorted A xs m) {k} (hk : k < xs.length) :
    let x := Positions.key A xs[k]
    Positions.base A x ≤ k ∧ k < Positions.base A x + A.count x := by
  have h := s.cell hk
  have ht := Positions.ord_lt (s.bound (List.getElem_mem hk))
  unfold Positions.cell at h
  dsimp
  omega

theorem Sorted.endAt {A xs m} (s : Sorted A xs m) {k} (hk : k < xs.length) :
    Positions.endAt A k = xs[k]+1 := by
  have h := (Positions.scatter (s.bound (List.getElem_mem hk))).2
  rw [s.cell hk] at h
  exact h

end RangeMode.Concrete
