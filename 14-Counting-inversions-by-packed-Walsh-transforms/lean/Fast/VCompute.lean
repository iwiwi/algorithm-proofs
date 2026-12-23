module

public import Fast.VRecipes

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

variable {q : Slice} {b k n h i e c : ℕ} {xs ys : List ℕ}

theorem packed_value (hx : Digits (2^h) xs) (hi : i < xs.length) :
    get h (enc h xs) i = value xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases i with _|i
    · exact get_enc_head _ _ _ hx.of_cons.1
    rw [get_succ,enc_tail _ _ _ hx.of_cons.1]
    exact ih hx.of_cons.2 (by simpa using hi)

theorem gt_prefix (hd : Digits (2^h) (classify b xs)) (hn : n ≤ xs.length) (r : ℕ) :
    countGt h (enc h (classify b xs)) n r = greater b (xs.take n) r := by
  induction n with
  | zero => simp [countGt,greater]
  | succ n ih =>
    have hv : get h (enc h (classify b xs)) n = value xs n/b := by
      rw [packed_value hd (by simp only [classify,List.length_map]; exact hn)]
      simp [classify,value,List.getElem?_eq_getElem hn]
    rw [countGt,Fin.sum_univ_castSucc]
    rw [snoc hn,greater,List.countP_append]
    unfold countGt greater at ih
    simp only [Fin.val_castSucc]
    rw [ih (by omega),Fin.val_last,hv]
    simp [ind]

theorem advance_eq (hd : Digits q.s (classify b ys)) (hl : ys.length=q.M)
    (xs : List ℕ) :
    advance q (carry q b xs) (enc q.h (classify b ys)) = carry q b (xs++ys) := by
  unfold advance carry
  congr 1
  funext j
  rw [get_join (fun _ => lane_fit q _) j,gt_prefix hd hl.ge,List.take_of_length_le hl.le,
    Nat.mod_add_mod]
  simp [greater]

theorem contribution {x : ℕ} (hd : Digits q.s (classify b ys))
    (hn : n < ys.length) (he : value ys n=x) (xs : List ℕ) :
    let z := enc q.h (classify b ys)
    bump q x (carry q b xs) z n (get q.h z n) =
      inc b (baseC q) (xs++ys.take n) x := by
  have hm : get q.h (enc q.h (classify b ys)) n = x/b := by
    rw [packed_value hd (by simp only [classify,List.length_map]; exact hn)]
    rw [← he]
    simp [classify,value,List.getElem?_eq_getElem hn]
  have hk : x/b < q.s := he ▸ class_lt hd (value_mem hn)
  simp only [bump,hm,gt_prefix hd hn.le,carry_get _ _ hk,inc]
  rw [add_assoc,← Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  simp [greater]

theorem packet_value (hi : i < (packet k xs n).length) :
    value (packet k xs n) i = value xs (n*k+i) := by
  rw [packet_length] at hi
  simp [value,packet,show i<k by omega]

theorem change_eq (hx : Digits q.R xs)
    (hu : Digits q.R (boost b (baseC q) xs))
    (hl : (packet q.M xs n).length=q.M)
    (hd : Digits q.s (classify b (packet q.M xs n))) (j : Fin q.s) :
    let ys := packet q.M xs n
    changeRow q j.val (q.rows ys j) (enc q.h (classify b ys)) (carry q b (xs.take (n*q.M))) =
      q.rows (packet q.M (boost b (baseC q) xs) n) j := by
  have h' : (packet q.M (boost b (baseC q) xs) n).length=q.M := by
    rw [packet_length,boost_length,← packet_length,hl]
  dsimp only
  have hr := q.rows_lt (packet q.M (boost b (baseC q) xs) n) j
  rw [q.Wrow] at hr
  apply word_eq (join_lt (fun _ => bump_bound (get_lt _ _ _) _ _ _ _)) hr
  intro i
  have hp : j.val*q.B+i.val < q.M := field_slot j.isLt i.isLt
  have hh : n*q.M+(j.val*q.B+i.val) < xs.length := by rw [packet_length] at hl; omega
  have ht : xs.take (n*q.M+(j.val*q.B+i.val)) =
      xs.take (n*q.M) ++ (packet q.M xs n).take (j.val*q.B+i.val) := by
    rw [packet,List.take_take,min_eq_left hp.le,List.take_add]
  rw [get_join (fun _ => bump_bound (get_lt _ _ _) _ _ _ _) i,q.rows_get,q.rows_get,
    packed_value (xs:=packet q.M xs n) ((hx.drop _).take _) (by rw [hl]; exact hp),
    packed_value (xs:=packet q.M (boost b (baseC q) xs) n) ((hu.drop _).take _) (by rw [h']; exact hp),
    packet_value (xs:=boost b (baseC q) xs) (by rw [h']; exact hp),boost_at hh,ht]
  have h : j.val*q.B+i.val < (packet q.M xs n).length := by rw [hl]; exact hp
  rw [packet_value h]
  exact contribution hd h (packet_value h) _

end Fast.Vec
