module

public import RangeMode.CrossStrip

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

/-- Dense IDs in order of last occurrence. Padding is strictly
increasing too, with no real key ever at a padding index. -/
def keys (A : List Nat) := heavy A 0 A
def value (A : List Nat) (k : Nat) := (keys A)[k]?.getD 0
def mult (A X : List Nat) (k : Nat) := Packed.entry (keys A) X k
def appearing (A X : List Nat) := Packed.selected (keys A).length (fun k => decide (0 < mult A X k))
def index (A X : List Nat) (i : Nat) :=
  (appearing A X)[i]?.getD ((keys A).length+i)

theorem keys_le (A : List Nat) : (keys A).length ≤ A.length := by
  suffices ∀ X, (heavy A 0 X).length ≤ X.length from this _
  intro X
  induction X with
  | nil => exact Nat.le_refl _
  | cons a X ih =>
    rw [heavy,List.length_cons]
    split
    · rw [List.length_cons]; omega
    · omega

theorem mult_bound (A X : List Nat) (k : Nat) : mult A X k ≤ X.length := by
  unfold mult Packed.entry
  cases (keys A)[k]? with
  | none => exact Nat.zero_le _
  | some y => exact List.count_le_length

theorem mass_le (A X : List Nat) : total (keys A).length (mult A X) ≤ X.length := by
  unfold mult
  rw [entries X (Nat.le_refl _)]
  exact mass_upper X _ (heavy_spec A 0 A).1

theorem appear_le (A X : List Nat) : (appearing A X).length ≤ X.length := by
  rw [appearing,selected_length]
  apply Nat.le_trans _ (mass_le A X)
  apply total_le; intro i _
  unfold bit; split
  · rename_i hi; exact of_decide_eq_true hi
  · exact Nat.zero_le _

theorem real (A X : List Nat) {i : Nat} (hi : i < (appearing A X).length) :
    index A X i < (keys A).length := by
  have hh : (appearing A X)[i] ∈ appearing A X := List.getElem_mem hi
  rw [index,List.getElem?_eq_getElem hi]
  exact (selected_mem.mp hh).1

theorem index_bound (A X : List Nat) (i : Nat) : index A X i ≤ A.length+i := by
  by_cases h : i < (appearing A X).length
  · exact Nat.le_trans (Nat.le_of_lt (real A X h)) (Nat.le_trans (keys_le _) (Nat.le_add_right _ _))
  · rw [index,List.getElem?_eq_none (by omega)]
    exact Nat.add_le_add_right (keys_le _) _

theorem index_mono (A X : List Nat) {i j : Nat} (h : i < j) : index A X i < index A X j := by
  by_cases hj : j < (appearing A X).length
  · have hi := Nat.lt_trans h hj
    have ho : (appearing A X).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rw [index,index,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    exact List.pairwise_iff_getElem.mp ho i j hi hj h
  · have hp : index A X j = (keys A).length+j := by
      rw [index,List.getElem?_eq_none (by omega),Option.getD_none]
    rw [hp]
    by_cases hi : i < (appearing A X).length
    · exact Nat.lt_add_right _ (real A X hi)
    · rw [index,List.getElem?_eq_none (by omega),Option.getD_none]
      omega

theorem locate {A X : List Nat} {k : Nat} (h : 0 < mult A X k) :
    ∃ i < X.length, index A X i = k := by
  have hk : k < (keys A).length := by
    apply Nat.lt_of_not_ge; intro hh
    simp [mult,Packed.entry,List.getElem?_eq_none hh] at h
  have hm : k ∈ appearing A X := selected_mem.mpr ⟨hk,decide_eq_true h⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i,Nat.lt_of_lt_of_le hi (appear_le A X),by simp [index,List.getElem?_eq_getElem hi,he]⟩

theorem submass (A X : List Nat) (m : Nat) :
    total m (fun i => mult A X (index A X i)) ≤ X.length := by
  let f := fun i k => mult A X k * bit (decide (index A X i = k))
  apply Nat.le_trans (m := total m fun i => total (keys A).length (f i))
  · apply total_le; intro i _
    by_cases hi : index A X i < (keys A).length
    · apply Nat.le_trans _ (one_term hi _); simp [f,bit]
    · simp [mult,Packed.entry,List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  rw [total_flip]
  apply Nat.le_trans _ (mass_le A X)
  apply total_le; intro k _
  unfold f; rw [total_scale]
  have hh : total m (fun i => bit (decide (index A X i = k))) ≤ 1 := by
    apply total_single
    intro i _ j _ he hf
    have ha := of_decide_eq_true he
    have hb := of_decide_eq_true hf
    by_cases h : i < j
    · have := index_mono A X h; omega
    by_cases h' : j < i
    · have := index_mono A X h'; omega
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (Nat.mul_one _))

end RangeMode.Cross
