module

public import Inv.Binary

@[expose] public section
namespace Inv

/-- Append unused higher ranks in increasing order. -/
def padded (xs : List Nat) (N : Nat) := xs ++ List.range' xs.length (N - xs.length)

theorem perm_pad {xs : List Nat} (hx : xs.Perm (List.range xs.length)) {N : Nat}
    (hN : xs.length ≤ N) : (padded xs N).Perm (List.range N) := by
  unfold padded
  rw [List.range'_eq_map_range]
  have h := hx.append_right ((List.range (N - xs.length)).map (fun i => xs.length + i))
  rwa [← List.range_add, Nat.add_sub_of_le hN] at h

theorem count_snoc {xs : List Nat} {x : Nat} (hx : ∀ y ∈ xs, y ≤ x) :
    count (xs ++ [x]) = count xs := by
  unfold count
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    have ha := hx a (by simp)
    specialize ih (fun y hy => hx y (by simp [hy]))
    simp [pairs, List.countP_append, ih, Nat.not_lt_of_ge ha]

theorem count_pad {xs : List Nat} (hx : xs.Perm (List.range xs.length)) (N : Nat) :
    count (padded xs N) = count xs := by
  unfold padded
  generalize N - xs.length = d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range'_1_concat, ← List.append_assoc, count_snoc, ih]
    intro y hy
    rcases List.mem_append.mp hy with hm | hm
    · have := List.mem_range.mp (hx.mem_iff.mp hm)
      omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hm
      simp; omega

/-- Remove a factor b of low digits. -/
def quotients (xs : List Nat) (b : Nat) := xs.map (fun x => x / b)

/-- In the stable order of prefix j retain the current base-a digit. -/
def row (xs : List Nat) (b a j : Nat) := bucket (quotients xs b) a j

theorem row_eq (xs : List Nat) (b a j : Nat) :
    row xs b a j = (xs.filter (fun x => x / (b*a) == j)).map (fun x => x / b % a) := by
  simp [row, bucket, quotients, List.filter_map, Function.comp_def, Nat.div_div_eq_div_mul]

theorem row_append (xs ys : List Nat) (b a j : Nat) :
    row (xs ++ ys) b a j = row xs b a j ++ row ys b a j := by
  simp only [row_eq, List.filter_append, List.map_append]

theorem row_lt {xs : List Nat} {b a j x : Nat} (ha : 0 < a)
    (hm : x ∈ row xs b a j) : x < a := by
  rw [row_eq] at hm
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hm
  exact Nat.mod_lt _ ha

/-- In a permutation each complete prefix class has its exact capacity. -/
theorem range_filter (s j N : Nat) (hs : 0 < s) (hj : (j+1)*s ≤ N) :
    (List.range N).filter (fun x => x / s == j) = List.range' (j*s) s := by
  have hN : N = j*s + s + (N - (j+1)*s) := by rw [Nat.succ_mul] at *; omega
  rw [hN, List.range_add, List.range_add]
  rw [List.filter_append, List.filter_append]
  have h1 : (List.range (j*s)).filter (fun x => x / s == j) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have e := (Nat.div_lt_iff_lt_mul hs).mpr (List.mem_range.mp hx)
    simpa using Nat.ne_of_lt e
  have h2 :
      ((List.range s).map (fun x => j*s+x)).filter (fun x => x / s == j) =
        (List.range s).map (fun x => j*s+x) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    exact beq_iff_eq.mpr (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega))
  have h3 :
      ((List.range (N - (j+1)*s)).map (fun x => j*s+s+x)).filter (fun x => x / s == j) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have e : j+1 ≤ (j*s+s+i)/s := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.succ_mul]; omega)
    simpa using Nat.ne_of_gt e
  rw [h1, h2, h3, List.nil_append, List.append_nil, List.range'_eq_map_range]

theorem row_length {xs : List Nat} {N b a j : Nat} (hx : xs.Perm (List.range N))
    (hs : 0 < b*a) (hj : (j+1)*(b*a) ≤ N) : (row xs b a j).length = b*a := by
  rw [row_eq, List.length_map, (hx.filter (fun x => x / (b*a) == j)).length_eq,
    range_filter _ _ _ hs hj, List.length_range']

theorem strip_eq {xs : List Nat} {P b a : Nat} (hb : 0 < b) (ha : 0 < a)
    (h : ∀ x ∈ xs, x < P * (b*a)) :
    count (quotients xs b) = count (quotients xs (b*a)) +
      total P (fun j => count (row xs b a j)) := by
  have h1 : ∀ x ∈ quotients xs b, x / a < P := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hb ha)).mpr (h y hy)
  simpa only [row, quotients, List.map_map, Function.comp_def, Nat.div_div_eq_div_mul]
    using count_split _ h1

theorem count_subtract (xs : List Nat) (a : Nat) (h : ∀ x ∈ xs, a ≤ x) :
    count (xs.map (fun x => x - a)) = count xs := by
  unfold count
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    specialize ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, pairs, ih, List.countP_map]
    congr 1
    apply List.countP_congr
    intro y hy
    have := h y (by simp [hy])
    simp only [Function.comp_apply, decide_eq_true_eq]
    omega

/-- High side with the bit just processed removed. -/
def upper (a : Nat) (xs : List Nat) := (high a xs).map (fun x => x - a)

theorem binary_row (a : Nat) (xs : List Nat) :
    count xs = toll a xs + count (low a xs) + count (upper a xs) := by
  unfold upper
  rw [count_subtract, ← binary]
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem split_digit (a x : Nat) (ha : 0 < a) :
    x/a = 2*(x/(a*2)) + (if x%(a*2) < a then 0 else 1) := by
  have h := Nat.div_add_mod (x/a) 2
  rw [Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self] at h
  have h2 := Nat.mod_lt x (Nat.mul_pos ha (by decide : 0 < 2))
  split
  · rw [Nat.div_eq_of_lt (a := x%(a*2)) (b := a) (by assumption)] at h
    omega
  · have he : x%(a*2)/a = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [he] at h
    omega

theorem child_low (xs : List Nat) (b a j : Nat) (ha : 0 < a) :
    low a (row xs b (a*2) j) = row xs b a (2*j) := by
  let q := quotients xs b
  change low a (bucket q (a*2) j) = bucket q a (2*j)
  unfold low bucket
  rw [List.filter_map, List.filter_filter]
  have he : q.filter (fun x => decide (x%(a*2) < a) && (x/(a*2) == j)) =
      q.filter (fun x => x/a == 2*j) := by
    apply List.filter_congr
    intro x _
    have hs := split_digit a x ha
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split at hs <;> omega
  simp only [Function.comp_def, he]
  apply List.map_congr_left
  intro x hx
  have hs := split_digit a x ha
  have hm := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hl : x%(a*2) < a := by split at hs <;> omega
  exact (Nat.mod_eq_of_lt hl).symm.trans (Nat.mod_mul_right_mod _ _ _)

theorem child_high (xs : List Nat) (b a j : Nat) (ha : 0 < a) :
    upper a (row xs b (a*2) j) = row xs b a (2*j+1) := by
  let q := quotients xs b
  change upper a (bucket q (a*2) j) = bucket q a (2*j+1)
  unfold upper high bucket
  rw [List.filter_map, List.filter_filter, List.map_map]
  have he : q.filter (fun x => decide (a ≤ x%(a*2)) && (x/(a*2) == j)) =
      q.filter (fun x => x/a == 2*j+1) := by
    apply List.filter_congr
    intro x _
    have hs := split_digit a x ha
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split at hs <;> omega
  simp only [Function.comp_def, he]
  apply List.map_congr_left
  intro x hx
  have hs := split_digit a x ha
  have hm := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hl : a ≤ x%(a*2) := by split at hs <;> omega
  have ht := Nat.mod_lt x (Nat.mul_pos ha (by decide : 0 < 2))
  rw [← Nat.mod_mul_right_mod x a 2, Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (show x%(a*2) - a < a by omega)]

end Inv
