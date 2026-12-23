module

public import Fast.Middle

@[expose] public section
namespace Fast.Tab
open Inv

theorem dig_map {f : ℕ → ℕ} {d : ℕ} (hf : ∀ x, f x < 2^d) (xs : List ℕ) :
    Digits (2^d) (xs.map f) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact hf y

theorem route_length {xs : List ℕ} {f g : ℕ → ℕ} {h : ℕ}
    (hf : Digits (2^h) (xs.map f)) :
    (route f g xs (2^h)).length = xs.length := by
  rw [← countLt_enc hf]
  apply Eq.trans (b:=∑ _ : Fin xs.length, (1 : ℕ))
  · exact Fintype.sum_congr _ _ (fun i => ind_true (get_lt _ _ _))
  simp

theorem route_map (xs : List ℕ) (f g u : ℕ → ℕ) (k : ℕ) :
    (route f g xs k).map u = route f (u ∘ g) xs k := by
  induction k with
  | zero => simp [route]
  | succ k ih => rw [route_succ,route_succ,List.map_append,ih,project,List.map_map]; rfl

theorem route_digits {g : ℕ → ℕ} {r : ℕ} (hg : ∀ x, g x < r)
    (f : ℕ → ℕ) (xs : List ℕ) (k : ℕ) : Digits r (route f g xs k) := by
  intro u hu
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
  exact hg x

namespace Slice

variable (q : Slice)
abbrev R := 2^q.L
def shard (i : Fin q.s) (x : ℕ) := get q.a x i.val
def splitRow (b x : ℕ) :=
  join q.block (fun i : Fin q.s => join q.a
    (fun j : Fin q.B => q.shard i (get q.L x j.val % b)))
def glueRow (x : ℕ) :=
  join q.L (fun j : Fin q.B => join q.a
    (fun i : Fin q.s => get q.a (get q.block x i.val) j.val))
def tags (b x : ℕ) :=
  join q.h (fun j : Fin q.B => get q.L x j.val / b % q.s)
def rows (xs : List ℕ) (i : Fin q.s) := get q.W (enc q.L xs) i.val
def slabs (xs : List ℕ) (i : Fin q.s) := enc q.a (xs.map (q.shard i))

theorem Rp : 0 < q.R := Nat.pow_pos (by decide)
theorem R_lt : q.R < q.U := q.cap_lt (by have := q.L_le_W; omega)

theorem rows_lt (xs : List ℕ) (i : Fin q.s) : q.rows xs i < 2^q.W := get_lt _ _ _

theorem shard_digits (xs : List ℕ) (i : Fin q.s) :
    Digits (2^q.a) (xs.map (q.shard i)) := dig_map (fun _ => get_lt _ _ _) _

theorem slabs_lt {xs : List ℕ} (e : xs.length = q.M) (i : Fin q.s) :
    q.slabs xs i < 2^q.W := by
  have h := enc_le (q.shard_digits xs i)
  rw [List.length_map,e] at h
  exact h

theorem split_lt (b x : ℕ) : q.splitRow b x < 2^q.W := by
  rw [← q.block_row]
  exact join_lt (fun _ => join_lt (fun _ => get_lt _ _ _))

theorem glue_lt (x : ℕ) : q.glueRow x < 2^q.W := by
  rw [q.Wrow]
  exact join_lt (fun _ => join_lt (fun _ => get_lt _ _ _))

theorem tags_lt (b x : ℕ) : q.tags b x < 2^(q.B*q.h) :=
  join_lt (fun _ => Nat.mod_lt _ q.sp)

theorem rows_packet {xs : List ℕ} (hx : Digits q.R xs) (i : Fin q.s) :
    q.rows xs i = enc q.L (packet q.B xs i.val) := by
  rw [rows,q.Wrow,get_enc_packet hx]

theorem index_lt (i : Fin q.s) (j : Fin q.B) :
    i.val*q.B+j.val < q.M := by
  have k := Nat.mul_le_mul_right q.B i.isLt
  rw [Nat.succ_mul] at k
  unfold M
  omega

theorem rows_get (xs : List ℕ) (i : Fin q.s) (j : Fin q.B) :
    get q.L (q.rows xs i) j.val = get q.L (enc q.L xs) (i.val*q.B+j.val) := by
  rw [rows,q.Wrow,field_get]

theorem split_get (b x : ℕ) (i : Fin q.s) (j : Fin q.B) :
    get q.a (get q.block (q.splitRow b x) i.val) j.val =
      q.shard i (get q.L x j.val % b) := by
  unfold splitRow shard block
  rw [get_join (fun _ => join_lt (fun _ => get_lt _ _ _)),get_join (fun _ => get_lt _ _ _)]

theorem glue_get (x : ℕ) (i : Fin q.s) (j : Fin q.B) :
    get q.a (get q.L (q.glueRow x) j.val) i.val =
      get q.a (get q.block x i.val) j.val := by
  rw [glueRow,L,get_join (fun _ => join_lt (fun _ => get_lt _ _ _)),get_join (fun _ => get_lt _ _ _)]

theorem tags_get (b x : ℕ) (j : Fin q.B) :
    get q.h (q.tags b x) j.val = get q.L x j.val / b % q.s :=
  get_join (fun _ => Nat.mod_lt _ q.sp) j

theorem tags_rows {xs : List ℕ} {b : ℕ} (hx : Digits q.R xs) (e : xs.length = q.M)
    (hf : Digits q.s (xs.map (· / b))) (i : Fin q.s) :
    q.tags b (q.rows xs i) = get (q.B*q.h) (enc q.h (xs.map (· / b))) i.val := by
  apply word_eq (q.tags_lt _ _) (get_lt _ _ _)
  intro j
  have he := get_enc_map hx hf (i:=i.val*q.B+j.val) (by rw [e]; exact q.index_lt i j)
  rw [q.tags_get,q.rows_get,field_get,← he,Nat.mod_eq_of_lt (get_lt _ _ _)]

end Slice

namespace Modulus
variable {q : Modulus} {xs : List ℕ} {b : ℕ} {x : Array q.toSlice}

theorem split_correct (hx : Digits q.R xs) (e : xs.length = q.M)
    (hy : ∀ i, x i < 2^q.W)
    (ht : q.transposed (fun j => q.splitRow b (q.rows xs j)) x) :
    x = q.slabs (xs.map (· % b)) := by
  funext i
  apply word_eq (n:=q.s) (d:=q.block) (by rw [q.block_row]; exact hy i)
    (by rw [q.block_row]; exact q.slabs_lt (by rw [List.length_map,e]) i)
  intro j
  apply word_eq (n:=q.B) (d:=q.a) (get_lt _ _ _) (get_lt _ _ _)
  intro k
  erw [ht,q.split_get,q.rows_get]
  simp only [Slice.slabs,List.map_map,field_get]
  exact (get_enc_map hx (dig_map (f:=q.shard i ∘ (· % b)) (fun _ => get_lt _ _ _) _) (by rw [e]; exact q.index_lt j k)).symm

theorem glue_correct (hx : Digits q.R xs) (e : xs.length = q.M)
    (ht : q.transposed (q.slabs xs) x) :
    (fun j => q.glueRow (x j)) = q.rows xs := by
  funext j
  apply word_eq (n:=q.B) (d:=q.L) (by rw [← q.Wrow]; exact q.glue_lt _)
    (by rw [← q.Wrow]; exact q.rows_lt _ _)
  intro k
  apply word_eq (n:=q.s) (d:=q.a) (get_lt _ _ _) (get_lt _ _ _)
  intro i
  erw [q.glue_get,ht,q.rows_get]
  simp only [Slice.slabs,Slice.block,field_get]
  exact get_enc_map hx (q.shard_digits xs i) (by rw [e]; exact q.index_lt j k)

theorem middle_correct (e : xs.length = q.M) (hf : Digits q.s (xs.map (· / b))) :
    (fun i => permute q.h q.a (enc q.h (xs.map (· / b))) (q.slabs (xs.map (· % b)) i)
      q.M q.s) = q.slabs (route (· / b) (· % b) xs q.s) := by
  funext i
  simp only [Slice.slabs,List.map_map,route_map]
  rw [← e,permute_enc hf (dig_map (f:=q.shard i ∘ (· % b)) (fun _ => get_lt _ _ _) _)]

end Modulus
end Fast.Tab
