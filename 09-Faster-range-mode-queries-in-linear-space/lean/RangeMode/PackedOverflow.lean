module

public import RangeMode.PackedNoise

@[expose] public section

/-! One pointer and one base value per block. Exceptional blocks have
all entries in a dense overflow array. A second, caller-supplied
table contains the bounded increments. -/
namespace RangeMode.Packed
open Probe Thin Digits

def selected (n : Nat) (f : Nat → Bool) := (List.range n).filter f

theorem selected_length (n : Nat) (f : Nat → Bool) :
    (selected n f).length = total n (fun i => bit (f i)) := by
  unfold selected
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,total]
    cases he : f n <;> simp [he,bit]

theorem selected_mem {n i : Nat} {f : Nat → Bool} :
    i ∈ selected n f ↔ i < n ∧ f i = true := by simp [selected]

theorem scaled_count (n r : Nat) (v : Nat → Nat) :
    (selected n (fun i => decide (r < v i))).length * r ≤ total n v := by
  rw [selected_length,← Corner.sum_times]
  apply total_le
  intro i _
  by_cases he : r < v i
  · simpa [he,bit] using Nat.le_of_lt he
  · simp [he,bit]

abbrev Rows := Nat → Nat → Nat

namespace Blocks

def delta (v : Rows) (w i : Nat) := v i w - v i 0
def inc (v : Rows) (cap i j : Nat) := min (delta v j i) (cap+1)
def long (v : Rows) (cap w i : Nat) := decide (cap < delta v w i)

def words (rows reserve : Nat) := rows + (rows + reserve)

def extra (v : Rows) (w : Nat) (xs : List Nat) :=
  pack w (fun h j => v (xs[h]?.getD 0) j)

def index (v : Rows) (rows cap w : Nat) : Mem :=
  let f := long v cap w
  let xs := selected rows f
  append rows (fun i => v i 0) (append rows
    (fun i => if f i then ((Bucket.rank xs i + 1 : Nat) : Int) else 0)
    (extra v w xs))

def read (m : Mem) (rows cap w i j diff : Nat) :=
  if diff ≤ cap then (m i).toNat+diff
  else
    let p := (view m rows i).toNat-1
    (view (view m rows) rows (pair w p j)).toNat

theorem enough {v : Rows} {rows cap w reserve : Nat} (hc : 0 < cap)
    (h : total rows (delta v w)*w ≤ reserve*cap) :
    (selected rows (long v cap w)).length * w ≤ reserve := by
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (scaled_count _ _ _)) h

theorem read_eq {v : Rows} {m : Mem} {rows reserve cap w i j : Nat}
    (hm : Agrees (words rows reserve) m (index v rows cap w)) (hc : 0 < cap)
    (h : total rows (delta v w)*w ≤ reserve*cap)
    (hi : i < rows) (hj : j < w)
    (h1 : v i 0 ≤ v i j) (h2 : v i j ≤ v i w) :
    read m rows cap w i j (inc v cap i j) = v i j := by
  let xs := selected rows (long v cap w)
  rw [read]
  split
  · rename_i hd
    have he := left_part hm i hi
    simp only [he,Int.toNat_natCast]
    unfold inc delta at *
    omega
  · rename_i hd
    have hl : long v cap w i = true := by
      unfold long
      unfold inc delta at hd
      apply decide_eq_true
      unfold delta; omega
    have hx : i ∈ xs := selected_mem.mpr ⟨hi,hl⟩
    have hr := right_part hm
    have he : view m rows i = ((Bucket.rank xs i + 1 : Nat) : Int) := by
      have ht := left_part hr i hi
      simp only [hl,ite_true] at ht
      exact ht
    obtain ⟨hu,hj'⟩ := Bucket.rank_spec hx
    have hp : pair w (Bucket.rank xs i) j < reserve :=
      Nat.lt_of_lt_of_le (pair_lt hu hj) (enough hc h)
    have hh : view (view m rows) rows (pair w (Bucket.rank xs i) j) =
        extra v w xs (pair w (Bucket.rank xs i) j) := right_part hr _ hp
    simp only [he,Int.toNat_natCast,Nat.add_sub_cancel,hh,extra,pack,pair_fst hj,pair_snd hj,
      hj',Option.getD_some]

end Blocks
end RangeMode.Packed
