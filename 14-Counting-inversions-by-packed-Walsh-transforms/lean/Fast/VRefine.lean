module

public import Fast.VPrefix

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

variable {b n e k x i j u v c : ℕ} {xs ys : List ℕ}

theorem inc_tag (hc : 0 < c) (xs : List ℕ) (e x : ℕ) :
    inc (e*c) c xs x / (e*c) = x/(e*c) := by
  rw [inc,mul_comm e c,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul x,
    Nat.add_comm,Nat.add_mul_div_right _ _ hc,Nat.div_eq_of_lt (Nat.mod_lt _ hc),zero_add]

theorem inc_record (hc : 0 < c) (hn : b*(e*k) ∣ n) (xs : List ℕ) (x : ℕ) :
    inc (e*c) c (line xs b n (e*k) c (x/(b*(e*k)))) (record b n (e*k) c xs x)
      % (e*c) = record b n e c xs x := by
  have he : above xs n x ≤ above xs (b*(e*k)) x := by
    obtain ⟨t,rfl⟩ := hn
    rw [above_split xs (b*(e*k)) t]
    omega
  have hp := above_split xs (b*e) k x
  rw [mul_assoc] at hp
  rw [inc,record_tag hc,line_greater hc]
  have er : record b n (e*k) c xs x / c = x/b%(e*k) := by
    rw [record,Nat.add_comm,Nat.add_mul_div_right _ _ hc,
      Nat.div_eq_of_lt (Nat.mod_lt _ hc),zero_add]
  have et : (record b n (e*k) c xs x + piece xs (b*e) k (x/(b*e)))%c =
      (above xs (b*e) x - above xs n x)%c := by
    unfold record
    rw [add_assoc,Nat.add_comm (_*c),Nat.add_mul_mod_self_right,Nat.mod_add_mod]
    congr 1
    omega
  rw [er,et,add_comm, mul_comm e c,Nat.mod_mul, Nat.add_mul_div_right _ _ hc,
    Nat.div_eq_of_lt (Nat.mod_lt _ hc),zero_add,Nat.add_mul_mod_self_right,Nat.mod_mod,
    Nat.mod_mul_right_mod,record,add_comm,mul_comm c]

theorem in_child (hi : i < k) (y j : ℕ) :
    y/k=j ∧ y%k=i ↔ y=j*k+i := by
  constructor
  · intro h
    rw [← h.1,← h.2,mul_comm,Nat.div_add_mod]
  intro h
  rw [h,Nat.add_comm (j*k),Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  exact ⟨rfl,rfl⟩

theorem line_refine (hc : 0 < c) (hn : b*(e*k) ∣ n) (hi : i < k)
    (xs : List ℕ) (j : ℕ) :
    bucket (boost (e*c) c (line xs b n (e*k) c j)) (e*c) i =
      line xs b n e c (j*k+i) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have h := in_child hi (x/(b*e)) j
    rw [Nat.div_div_eq_div_mul,mul_assoc] at h
    rw [line_snoc,line_snoc]
    by_cases hh : x/(b*(e*k))=j
    · rw [ite_eq_left hh,boost_snoc,bucket_append,ih]
      simp only [← h]
      subst j
      by_cases ht : x/(b*e)%k=i
      · simp [bucket,inc_tag hc,record_tag hc,ht,inc_record hc hn]
      simp [bucket,inc_tag hc,record_tag hc,ht]
    simp [hh,← h,ih]

theorem boost_digits (hc : 0 < c) (he : 0 < e) (h : Digits (e*c*k) xs) :
    Digits (e*c*k) (boost (e*c) c xs) := by
  have hr : 0 < e*c := Nat.mul_pos he hc
  induction xs using List.reverseRecOn with
  | nil => exact .nil _
  | append_singleton xs x ih =>
    rw [boost_snoc]
    apply (ih (fun y hy => h y (List.mem_append_left _ hy))).append
    apply Digits.cons _ (.nil _)
    rw [mul_comm (e*c),← Nat.div_lt_iff_lt_mul hr,inc_tag hc,Nat.div_lt_iff_lt_mul hr,
      mul_comm k]
    exact h x (by simp)

theorem line_last {a : Inv.Scale} {d : ℕ}
    (hp : xs.Perm (List.range a.N)) (hi : i < a.N) (c : ℕ) :
    let x := value xs i
    let u := x/b
    value (line xs b (b*d) 1 c u) (seen (xs.take i) b u) =
      piece (xs.take i) b d u % c := by
  have hl := hp.length_eq
  rw [List.length_range] at hl
  let x := value xs i
  let u := x/b
  have he : (line (xs.take i) b (b*d) 1 c u).length=seen (xs.take i) b u := by
    rw [line_length,seen_row,mul_one]
  have hr : record b (b*d) 1 c (xs.take i) x = piece (xs.take i) b d u % c := by
    simp [record,Nat.mod_one,above_split (xs.take i) b d x,u]
  have ht : line xs b (b*d) 1 c u = line (xs.take (i+1)) b (b*d) 1 c u ++
      traceRows (fun y => y/(b*1)==u) (record b (b*d) 1 c) (xs.take (i+1)) (xs.drop (i+1)) := by
    conv => lhs; arg 1; rw [← List.take_append_drop (i+1) xs]
    simp only [line,trace_append,List.nil_append]
  rw [snoc (by omega),line_snoc,ite_eq_left (by simp [u,x]),List.append_assoc] at ht
  change value (line xs b (b*d) 1 c u) _ = _
  rw [ht,value,List.getElem?_append_right he.le,he,Nat.sub_self]
  exact hr

end Fast.Vec
