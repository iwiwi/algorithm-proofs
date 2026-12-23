module

public import Fast.VRecover

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- A stable filter with access to preceding records. -/
def traceRows (keep : ℕ → Bool) (f : List ℕ → ℕ → ℕ) (pre : List ℕ) :
    List ℕ → List ℕ
  | [] => []
  | x :: xs => (if keep x then [f pre x] else []) ++ traceRows keep f (pre++[x]) xs

theorem trace_append (p : ℕ → Bool) (f : List ℕ → ℕ → ℕ) (pre xs ys : List ℕ) :
    traceRows p f pre (xs++ys) = traceRows p f pre xs ++ traceRows p f (pre++xs) ys := by
  induction xs generalizing pre with
  | nil => simp [traceRows]
  | cons x xs ih => simp only [List.cons_append,traceRows,ih,List.append_assoc,List.nil_append]

theorem trace_snoc (p : ℕ → Bool) (f : List ℕ → ℕ → ℕ) (xs : List ℕ) (x : ℕ) :
    traceRows p f [] (xs++[x]) = traceRows p f [] xs ++ (if p x then [f xs x] else []) := by
  simp only [trace_append,traceRows,List.nil_append,List.append_nil]

theorem trace_length (p : ℕ → Bool) (f : List ℕ → ℕ → ℕ) (pre xs : List ℕ) :
    (traceRows p f pre xs).length = xs.countP p := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [traceRows,List.countP_cons,List.length_append,ih]
    split <;> simp_all [add_comm]

def inc (v c : ℕ) (xs : List ℕ) (x : ℕ) :=
  x/c*c + (x+greater v xs (x/v))%c

/-- Increase the low fields according to the order of the high tags. -/
def boost (v c : ℕ) := traceRows (fun _ => true) (inc v c) []

variable {b d e k x y i j u v c n : ℕ} {xs ys : List ℕ}

@[simp] theorem boost_length (v c : ℕ) (xs : List ℕ) : (boost v c xs).length=xs.length := by
  simp [boost,trace_length]

theorem boost_snoc (xs : List ℕ) (v c x : ℕ) :
    boost v c (xs++[x]) = boost v c xs ++ [inc v c xs x] := by
  simp only [boost,trace_snoc,ite_true]

theorem boost_take (xs : List ℕ) (v c n : ℕ) :
    (boost v c xs).take n = boost v c (xs.take n) := by
  by_cases h : n ≤ xs.length
  · have h' : (boost v c (xs.take n)).length=n := by rw [boost_length,List.length_take_of_le h]
    conv => lhs; arg 2; arg 3; rw [← List.take_append_drop n xs]
    unfold boost at *
    rw [trace_append,List.take_append_of_le_length h'.ge,List.take_of_length_le h'.le]
  rw [List.take_of_length_le (by rw [boost_length]; omega),List.take_of_length_le (by omega)]

theorem boost_at (hi : i < xs.length) (v c : ℕ) :
    value (boost v c xs) i = inc v c (xs.take i) (value xs i) := by
  have h := boost_take xs v c (i+1)
  rw [snoc (by rw [boost_length]; exact hi),snoc hi,boost_snoc,boost_take] at h
  simpa using (List.append_cancel_left h)

/-- A record with e remaining digit values in a strip of absolute scale n. -/
def record (b n e c : ℕ) (xs : List ℕ) (x : ℕ) :=
  (x/b%e)*c + (above xs (b*e) x - above xs n x)%c

def line (xs : List ℕ) (b n e c j : ℕ) :=
  traceRows (fun x => x/(b*e)==j) (record b n e c) [] xs

theorem line_snoc (xs : List ℕ) (b n e c j x : ℕ) :
    line (xs++[x]) b n e c j = line xs b n e c j ++
      (if x/(b*e)=j then [record b n e c xs x] else []) := by
  simp only [line,trace_snoc,beq_iff_eq]

theorem line_length (xs : List ℕ) (b n e c j : ℕ) :
    (line xs b n e c j).length = (row xs b e j).length := by
  rw [line,trace_length,seen_row]; rfl

theorem record_lt (he : 0 < e) (hc : 0 < c) (xs : List ℕ) (b n x : ℕ) :
    record b n e c xs x < e*c := by
  unfold record
  have h := Nat.mul_le_mul_right c (Nat.mod_lt (x/b) he)
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left (Nat.mod_lt _ hc) _).trans_le h

theorem line_digits (he : 0 < e) (hc : 0 < c) (xs : List ℕ) (b n j : ℕ) :
    Digits (e*c) (line xs b n e c j) := by
  induction xs using List.reverseRecOn with
  | nil => exact .nil _
  | append_singleton xs x ih =>
    rw [line_snoc]
    apply ih.append
    split
    · exact .cons (record_lt he hc xs b n x) (.nil _)
    exact .nil _

theorem line_first (xs : List ℕ) (b d c j : ℕ) :
    line xs b (b*d) d c j = (row xs b d j).map (· * c) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [line_snoc,row_append,List.map_append,ih]
    by_cases h : x/(b*d)=j <;> simp [record,row_eq,h]

theorem record_tag (hc : 0 < c) (xs : List ℕ) (b n e k x : ℕ) :
    record b n (e*k) c xs x / (e*c) = x/(b*e)%k := by
  rw [mul_comm e c,← Nat.div_div_eq_div_mul,record,Nat.add_comm,Nat.add_mul_div_right _ _ hc,
    Nat.div_eq_of_lt (Nat.mod_lt _ hc),zero_add,Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul]

theorem line_greater (hc : 0 < c) (xs : List ℕ) (b n e k x : ℕ) :
    greater (e*c) (line xs b n (e*k) c (x/(b*(e*k)))) (x/(b*e)%k) =
      piece xs (b*e) k (x/(b*e)) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs y ih =>
    rw [line_snoc,piece_append]
    unfold greater at *
    rw [List.countP_append,ih]
    by_cases h : y/(b*(e*k))=x/(b*(e*k))
    · simp [h,record_tag hc,Nat.div_div_eq_div_mul,mul_assoc]
    simp [h,Ne.symm h,Nat.div_div_eq_div_mul,mul_assoc]

end Fast.Vec
