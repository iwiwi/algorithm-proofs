module

public import Fast.Recipes
public import Inv.Stream

@[expose] public section
namespace Fast.Tab
open Inv

/-- A mathematical packing. Long lists need not fit in a machine word. -/
def enc (w : ℕ) (xs : List ℕ) := pack (2^w) xs

def project (f g : ℕ → ℕ) (x : List ℕ) (d : ℕ) :=
  (x.filter (fun u => f u == d)).map g

def route (f g : ℕ → ℕ) (x : List ℕ) (k : ℕ) :=
  (List.range k).flatMap (project f g x)

def countEq (h z n d : ℕ) := ∑ i : Fin n, ind (get h z i.val = d)
def countLt (h z n d : ℕ) := ∑ i : Fin n, ind (get h z i.val < d)

def panel (h w z y n d : ℕ) := ∑ i : Fin n,
  2^(countEq h z i.val d*w)*(ind (get h z i.val = d)*get w y i.val)

def permute (h w z y n k : ℕ) := ∑ d : Fin k,
  2^(countLt h z n d.val*w)*panel h w z y n d.val

variable {h w z y n d k : ℕ} {xs : List ℕ} {f g : ℕ → ℕ}

theorem enc_le (hx : Digits (2^w) xs) : enc w xs < 2^(xs.length*w) := by
  rw [mul_comm,pow_mul]
  exact hx.pack_lt

theorem enc_cons (w x : ℕ) (xs : List ℕ) :
    enc w (x::xs) = x+2^w*enc w xs := rfl

theorem enc_join (w : ℕ) (v : Fin n → ℕ) :
    enc w (List.ofFn v) = join w v := by
  induction n with
  | zero => simp [enc,pack,join]
  | succ n ih => rw [List.ofFn_succ,enc_cons,join_succ,ih]

theorem enc_append (w : ℕ) (xs ys : List ℕ) :
    enc w (xs++ys) = enc w xs + 2^(xs.length*w)*enc w ys := by
  rw [mul_comm xs.length w,pow_mul]
  exact pack_append _ _ _

theorem get_enc_packet (hx : Digits (2^w) xs) (m i : ℕ) :
    get (m*w) (enc w xs) i = enc w (packet m xs i) := by
  unfold enc packet get
  rw [(hx.drop _).pack_take (by positivity),hx.pack_drop (by positivity),
    ← pow_mul,← pow_mul,mul_comm w (i*m),mul_comm w m,mul_assoc]

theorem get_enc_head (w x : ℕ) (xs : List ℕ) (e : x < 2^w) :
    get w (enc w (x::xs)) 0 = x := by
  rw [enc_cons,get_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e]

theorem enc_tail (w x : ℕ) (xs : List ℕ) (e : x < 2^w) :
    enc w (x::xs) / 2^w = enc w xs := by
  rw [enc_cons,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt e,zero_add]

theorem get_enc_map {i : ℕ} (hx : Digits (2^h) xs)
    (hf : Digits (2^w) (xs.map f)) (hi : i < xs.length) :
    get w (enc w (xs.map f)) i = f (get h (enc h xs) i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.map_cons] at hf ⊢
    cases i with
    | zero => rw [get_enc_head _ _ _ hx.of_cons.1,get_enc_head _ _ _ hf.of_cons.1]
    | succ i =>
      rw [get_succ,get_succ,enc_tail _ _ _ hf.of_cons.1,enc_tail _ _ _ hx.of_cons.1]
      exact ih hx.of_cons.2 hf.of_cons.2 (by simpa using hi)

theorem countEq_succ (h z n d : ℕ) :
    countEq h z (n+1) d = ind (z%2^h = d) + countEq h (z/2^h) n d := by
  unfold countEq
  rw [Fin.sum_univ_succ]
  simp [get_succ]

theorem countLt_succ (h z n d : ℕ) :
    countLt h z (n+1) d = ind (z%2^h < d) + countLt h (z/2^h) n d := by
  unfold countLt
  rw [Fin.sum_univ_succ]
  simp [get_succ]

theorem count_le (h z n d : ℕ) :
    countEq h z n d ≤ n ∧ countLt h z n d ≤ n := by
  constructor
  · unfold countEq
    exact (Finset.sum_le_sum (fun _ _ => ind_le _)).trans (by simp)
  · unfold countLt
    exact (Finset.sum_le_sum (fun _ _ => ind_le _)).trans (by simp)

theorem countEq_enc (hf : Digits (2^h) (xs.map f)) (d : ℕ) :
    countEq h (enc h (xs.map f)) xs.length d = (project f g xs d).length := by
  induction xs with
  | nil => simp [countEq,project]
  | cons x xs ih =>
    rw [List.map_cons] at hf ⊢
    rw [List.length_cons,countEq_succ,← get_zero,get_enc_head _ _ _ hf.of_cons.1,
      enc_tail _ _ _ hf.of_cons.1,ih hf.of_cons.2]
    by_cases e : f x = d <;> simp [project,e,ind,Nat.add_comm]

theorem route_succ (f g : ℕ → ℕ) (xs : List ℕ) (d : ℕ) :
    route f g xs (d+1) = route f g xs d ++ project f g xs d := by
  simp [route,List.range_succ]

theorem countLt_next (h z n d : ℕ) :
    countLt h z n (d+1) = countLt h z n d + countEq h z n d := by
  unfold countLt countEq
  rw [← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro i
  unfold ind
  split_ifs <;> omega

theorem countLt_enc (hf : Digits (2^h) (xs.map f)) (d : ℕ) :
    countLt h (enc h (xs.map f)) xs.length d = (route f g xs d).length := by
  induction d with
  | zero => simp [countLt,ind,route]
  | succ d ih => rw [route_succ,List.length_append,countLt_next,ih,countEq_enc (g:=g) hf]

theorem panel_cons (h w z y n d : ℕ) :
    panel h w z y (n+1) d =
      ind (z%2^h=d)*(y%2^w) + 2^(ind (z%2^h=d)*w)*panel h w (z/2^h) (y/2^w) n d := by
  unfold panel
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,get_zero,Fin.val_succ,countEq_succ,get_succ,add_mul,pow_add,mul_assoc]
  simp [countEq]

theorem panel_enc (hf : Digits (2^h) (xs.map f)) (hg : Digits (2^w) (xs.map g)) (d : ℕ) :
    panel h w (enc h (xs.map f)) (enc w (xs.map g)) xs.length d = enc w (project f g xs d) := by
  induction xs with
  | nil => simp [panel,project,enc,pack]
  | cons x xs ih =>
    rw [List.map_cons] at hf hg
    rw [List.map_cons,List.map_cons,List.length_cons,panel_cons,
      ← get_zero,← get_zero w,get_enc_head _ _ _ hf.of_cons.1,
      get_enc_head _ _ _ hg.of_cons.1,enc_tail _ _ _ hf.of_cons.1,enc_tail _ _ _ hg.of_cons.1,
      ih hf.of_cons.2 hg.of_cons.2]
    by_cases e : f x = d <;> simp [project,e,ind,enc_cons]

theorem permute_enc (hf : Digits (2^h) (xs.map f)) (hg : Digits (2^w) (xs.map g)) (k : ℕ) :
    permute h w (enc h (xs.map f)) (enc w (xs.map g)) xs.length k = enc w (route f g xs k) := by
  induction k with
  | zero => simp [permute,enc,route,pack]
  | succ k ih =>
    rw [permute,Fin.sum_univ_castSucc,route_succ,enc_append]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← permute,ih,countLt_enc (g:=g) hf,panel_enc hf hg]

end Fast.Tab
