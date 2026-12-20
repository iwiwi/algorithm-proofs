module

public import Shellsort.Charges

/-!
# Accounting for individual insertions

For a key at chain index j, let a be the number of earlier keys no
larger than the current one. The cost is j minus max(0,a−1). This also
holds on arrays with repeated keys.
-/

@[expose] public section
namespace Shellsort.Rank

def key (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def below (xs : List Nat) (t : Nat) : Mark := fun j => decide (key xs j < t)

def rankOf (t : Nat) (xs : List Nat) := (xs.filter fun a => decide (a < t)).length

def price (xs : List Nat) (h p : Nat) := fee h (below xs (key xs p + 1)) p

def rebate (xs : List Nat) (h p : Nat) := loss h (below xs (key xs p + 1)) p

def units (xs : List Nat) (j : Nat) :=
  j - (rankOf (key xs j + 1) (xs.take j) - 1)

theorem rank_perm {xs ys : List Nat} (t : Nat) (hs : xs.Perm ys) :
    rankOf t xs = rankOf t ys := (hs.filter _).length_eq

theorem insertion (x : Nat) (ys : List Nat) (hy : ys.Pairwise (· ≥ ·)) :
    (back x ys).1.Pairwise (· ≥ ·) ∧
    (back x ys).2 = ys.length - (rankOf (x+1) ys - 1) := by
  induction ys with
  | nil => simp [back]
  | cons y ys ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hy
    have ht := ih h₂
    simp only [back]
    split
    next h =>
      have hr : rankOf (x+1) (y::ys) = rankOf (x+1) ys := by
        simp [rankOf,show ¬ y < x+1 by omega]
      have hle : rankOf (x+1) ys ≤ ys.length := List.length_filter_le _ _
      constructor
      · apply List.pairwise_cons.mpr
        refine ⟨?_,ht.1⟩
        intro z hz
        rcases List.mem_cons.mp ((back_perm x ys).mem_iff.mp hz) with rfl|hz
        · exact Nat.le_of_lt h
        · exact h₁ z hz
      · rw [hr,List.length_cons]
        simp only [ht.2]
        omega
    next h =>
      have hs (z : Nat) (hz : z ∈ y::ys) : z ≤ x := by
        rcases List.mem_cons.mp hz with rfl|hz
        · omega
        · have := h₁ z hz
          omega
      have hr : rankOf (x+1) (y::ys) = (y::ys).length :=
        List.length_filter_eq_length_iff.mpr fun z hz =>
          decide_eq_true (Nat.lt_succ_of_le (hs z hz))
      refine ⟨List.pairwise_cons.mpr ⟨hs, List.pairwise_cons.mpr ⟨h₁,h₂⟩⟩,?_⟩
      simp [hr]

theorem chain_append (xs : List Nat) (x : Nat) :
    chain (xs ++ [x]) =
      ((back x (chain xs).1.reverse).1.reverse,(chain xs).2 + (back x (chain xs).1.reverse).2) := by
  simp only [chain,List.foldl_append,List.foldl_cons,List.foldl_nil,List.reverse_reverse]

theorem chain_info (xs : List Nat) :
    (chain xs).1.Pairwise (· ≤ ·) ∧
    (chain xs).2 = ((List.range xs.length).map (units xs)).sum := by
  suffices ∀ l : List Nat, (chain l.reverse).1.Pairwise (· ≤ ·) ∧
      (chain l.reverse).2 = ((List.range l.reverse.length).map (units l.reverse)).sum by
    simpa using this xs.reverse
  intro l
  induction l with
  | nil => simp [chain]
  | cons x l ih =>
    let a := l.reverse
    have hf : (chain a).1.reverse.Pairwise (· ≥ ·) :=
      List.pairwise_reverse.mpr ih.1
    obtain ⟨h₁,h₂⟩ := insertion x _ hf
    have hp := (List.reverse_perm (chain a).1).trans (chain_perm _)
    rw [hp.length_eq,rank_perm _ hp] at h₂
    rw [List.reverse_cons,chain_append]
    refine ⟨List.pairwise_reverse.mpr h₁,?_⟩
    change (chain a).2 + (back x (chain a).1.reverse).2 =
      ((List.range (a++[x]).length).map (units (a++[x]))).sum
    have he : (List.range a.length).map (units (a++[x])) = (List.range a.length).map (units a) := by
      apply List.map_congr_left
      intro j hj
      have h := List.mem_range.mp hj
      simp only [units,key,List.getElem?_append_left h,List.take_append_of_le_length (Nat.le_of_lt h)]
    rw [List.length_append,List.length_singleton,List.range_succ,List.map_append,he,List.sum_append,h₂]
    simp only [List.map_singleton,List.sum_singleton]
    have hlast : units (a++[x]) a.length = a.length - (rankOf (x+1) a-1) := by
      simp [units,key]
    rw [hlast,ih.2]

theorem rank_map (xs ps : List Nat) (t : Nat) :
    rankOf t (ps.map (key xs)) = mass (below xs t) ps := by
  rw [rankOf,List.filter_map,List.length_map]
  rfl

theorem prefix_positions (n : Nat) {h r j : Nat} (hp : 0 < h) (hr : r < h)
    (hj : j < (positions n h r).length) :
    (positions n h r).take j = positions (r+h*j) h r := by
  have hf := earlier_length (r+h*j) hp
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hr,Nat.zero_add,pos_len] at hf
  rw [pos_len] at hj
  unfold positions
  rw [←List.map_take,List.take_range,Nat.min_eq_left (Nat.le_of_lt hj),hf]

theorem stride_key (xs : List Nat) {h r j : Nat}
    (hj : j < (positions xs.length h r).length) :
    key (stride xs h r) j = key xs (r+h*j) := by
  rw [key,stride,List.getElem?_map,List.getElem?_eq_getElem hj]
  simp [positions,key]

theorem chain_sum (xs : List Nat) {h r : Nat} (hp : 0 < h) (hr : r < h) :
    (chain (stride xs h r)).2 = ((positions xs.length h r).map (price xs h)).sum := by
  rw [(chain_info _).2,stride_length]
  unfold positions
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hj' : j < (positions xs.length h r).length := by rw [pos_len]; exact List.mem_range.mp hj
  have hs : (stride xs h r).take j = (positions (r+h*j) h r).map (key xs) := by
    rw [←prefix_positions _ hp hr hj',List.map_take]
    rfl
  simp only [units,stride_key xs hj',hs,rank_map,Function.comp_apply,price,fee,loss,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hr,Nat.zero_add]

theorem sum_rows {α : Type} (rs : List α) (g : α → List Nat) :
    (rs.flatMap g).sum = (rs.map (fun r => (g r).sum)).sum := by
  induction rs <;> simp_all

theorem total (xs : List Nat) {h : Nat} (hp : 0 < h) :
    (pass xs h).2 = ((List.range xs.length).map (price xs h)).sum := by
  rw [← ((layout xs.length hp).map (price xs h)).sum_nat,List.map_flatMap,sum_rows]
  unfold pass
  simp only [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun r hr => chain_sum xs hp (List.mem_range.mp hr)))

end Shellsort.Rank
