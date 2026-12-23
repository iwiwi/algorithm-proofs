module

public import Fast.Move

@[expose] public section
namespace Fast.Tab
open Inv

/-- Prefix of the stable concatenation, also used for old child sizes. -/
abbrev prior (b : ℕ) (xs : List ℕ) (d : ℕ) := route (· / b) (· % b) xs d
def greater (b : ℕ) (xs : List ℕ) (d : ℕ) := xs.countP (fun x => decide (d < x / b))
def between (b : ℕ) (xs ys : List ℕ) (d : ℕ) :=
  greater b xs d * (bucket ys b d).length

variable {b d k n : ℕ} {xs ys : List ℕ}

theorem class_lt (h : Digits k (classify b xs)) {x : ℕ} (e : x ∈ xs) : x/b < k :=
  h _ (List.mem_map.mpr ⟨x,e,rfl⟩)

theorem class_mono {u : ℕ} (e : k ≤ u) (h : Digits k (classify b xs)) :
    Digits u (classify b xs) := fun _ h' => (h _ h').trans_le e

theorem class_append : Digits k (classify b (xs++ys)) ↔
    Digits k (classify b xs) ∧ Digits k (classify b ys) := by
  unfold classify
  rw [List.map_append]
  exact ⟨fun h => ⟨fun x e => h x (List.mem_append_left _ e),fun x e =>
    h x (List.mem_append_right _ e)⟩,fun h => h.1.append h.2⟩

theorem bucket_append (xs ys : List ℕ) (b d : ℕ) :
    bucket (xs++ys) b d = bucket xs b d ++ bucket ys b d := by simp [bucket]

theorem bucket_digits (h : 0 < b) (xs : List ℕ) (d : ℕ) :
    Digits b (bucket xs b d) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ h

theorem prior_next (xs : List ℕ) (b d : ℕ) :
    prior b xs (d+1) = prior b xs d ++ bucket xs b d := route_succ _ _ _ _

theorem prior_total (xs : List ℕ) (b k : ℕ) :
    (prior b xs k).length = total k (fun d => (bucket xs b d).length) := by
  induction k with
  | zero => simp [prior,route]
  | succ k ih => rw [prior_next,List.length_append,total_succ,ih]

theorem prior_cons (x : ℕ) (xs : List ℕ) (b k : ℕ) :
    (prior b (x::xs) k).length = (prior b xs k).length + ind (x/b < k) := by
  induction k with
  | zero => simp [prior,route,ind]
  | succ k ih =>
    rw [prior_next,prior_next,List.length_append,List.length_append,ih]
    by_cases e : x/b=k
    · simp [bucket,e,ind]; omega
    simp [bucket,e,ind]; split_ifs <;> omega

theorem prior_le (xs : List ℕ) (b k : ℕ) : (prior b xs k).length ≤ xs.length := by
  induction xs with
  | nil => simp [prior_total,bucket]
  | cons x xs ih =>
    rw [prior_cons,List.length_cons]; exact Nat.add_le_add ih (ind_le _)

theorem prior_eq (h : Digits k (classify b xs)) : (prior b xs k).length = xs.length := by
  induction xs with
  | nil => simp [prior_total,bucket]
  | cons x xs ih =>
    have he := Digits.of_cons h
    rw [prior_cons,ih he.2,ind_true he.1,List.length_cons]

theorem greater_eq (xs : List ℕ) (b d : ℕ) :
    greater b xs d = xs.length-(prior b xs (d+1)).length := by
  have e : greater b xs d + (prior b xs (d+1)).length = xs.length := by
    induction xs with
    | nil => simp [greater,prior_total,bucket]
    | cons x xs ih =>
      rw [prior_cons,List.length_cons]
      unfold greater at *
      simp only [List.countP_cons,decide_eq_true_eq,ind]
      split_ifs <;> omega
  omega

theorem cross_cons (xs ys : List ℕ) (y : ℕ) (b : ℕ) :
    cross (fun x y => decide (y < x)) (classify b xs) (classify b (y::ys)) =
    cross (fun x y => decide (y < x)) (classify b xs) (classify b ys) +
      greater b xs (y/b) := by
  induction xs with
  | nil => simp [classify,greater,cross]
  | cons x xs ih =>
    simp only [classify,List.map_cons,cross,List.countP_cons,greater] at *
    omega

theorem cross_eq (xs : List ℕ) (hy : Digits k (classify b ys)) :
    cross (fun x y => decide (y < x)) (classify b xs) (classify b ys) =
      total k (between b xs ys) := by
  induction ys with
  | nil =>
    have e : total k (between b xs []) = 0 := by
      rw [← total_nil k]; apply total_congr; intro i _; simp [between,bucket]
    rw [e]
    clear e
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [classify,cross] at *; exact ih
  | cons y ys ih =>
    have h := Digits.of_cons hy
    rw [cross_cons,ih h.2,← total_one h.1 (greater b xs (y/b)),← total_add]
    apply total_congr
    intro i _
    by_cases e : y/b=i <;> simp [between,bucket,e,Nat.mul_succ]

theorem combine_count (xs : List ℕ) (hy : Digits k (classify b ys)) :
    count (classify b (xs++ys)) = count (classify b xs) + count (classify b ys) +
      total k (between b xs ys) := by
  rw [← cross_eq xs hy]
  unfold classify count
  rw [List.map_append,pairs_append]

def expense (B b : ℕ) (ys : List ℕ) (d : ℕ) := ((bucket ys b d).length/B+1)*300

theorem expense_sum {B : ℕ} (hb : 0 < B) (b : ℕ) (ys : List ℕ) (k : ℕ) :
    total k (expense B b ys) ≤ (ys.length/B+k)*300 := by
  unfold expense
  rw [total_pull,total_add,total_const,mul_one]
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  rw [Nat.le_div_iff_mul_le hb,← total_pull]
  exact (total_mono (g:=fun d => (bucket ys b d).length)
    (fun _ _ => by rw [mul_comm]; exact Nat.mul_div_le _ _)).trans
    ((prior_total ys b k).ge.trans (prior_le _ _ _))

end Fast.Tab
