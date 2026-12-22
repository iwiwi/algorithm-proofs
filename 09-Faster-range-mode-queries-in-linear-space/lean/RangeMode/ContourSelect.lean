module

public import RangeMode.PackedTrade

@[expose] public section

/-! Lookup table for a short monotone word. A single indexed read
implements the selection of the jth mark for all legal encodings. -/
namespace RangeMode.Contour
open Probe Thin Packed Digits

theorem count_cut (u k : Nat) :
    total u (fun i => bit (decide (i ≤ k))) = min u (k+1) := by
  induction u with
  | zero => simp [total]
  | succ u ih =>
    rw [total,ih]
    by_cases h : u ≤ k
    · simp only [h,decide_true,bit,ite_true]; omega
    · simp only [h,decide_false,bit,Bool.false_eq_true,ite_false]; omega

def selectVal (w x j : Nat) :=
  total (2*w) (fun i => bit (decide ((Unary.pop i x).val ≤ j))) - (j+1)

theorem selectVal_bound (w x j : Nat) : selectVal w x j ≤ 2*w := by
  have he : total (2*w) (fun i => bit (decide ((Unary.pop i x).val ≤ j))) ≤ 2*w*1 :=
    total_bound (fun i _ => bit_le _)
  unfold selectVal; omega

theorem selectVal_ok {w j : Nat} {f : Nat → Nat} (hf : Unary.Row w f) (hj : j < w) :
    selectVal w (Unary.chunk w f (2*w) 0) j = f j := by
  have h1 : total (2*w) (fun i =>
      bit (decide ((Unary.pop i (Unary.chunk w f (2*w) 0)).val ≤ j))) =
      total (2*w) (fun i => bit (decide (i ≤ j+f j))) := by
    apply total_congr; intro i hi
    have he := Unary.pop_rank w f (Nat.le_of_lt hi) 0
    simp only [Unary.rank,Nat.zero_add] at he
    have ht := Unary.rank_iff hf (Nat.le_of_lt hj) i
    by_cases h2 : i ≤ j+f j
    · simp [he,h2,show Unary.rank w f i ≤ j by omega]
    · simp [he,h2,show ¬Unary.rank w f i ≤ j by omega]
  rw [selectVal,h1,count_cut]
  have hv := hf.small j (Nat.le_of_lt hj)
  omega

def selWords (w : Nat) := 2^(2*w)*w
def selTable (w : Nat) : Mem := pack w (fun x j => selectVal w x j)
def select (w : Nat) (m : Mem) (x j : Nat) := (m (pair w x j)).toNat

theorem select_ok {w j : Nat} {m : Mem} {f : Nat → Nat}
    (hm : Agrees (selWords w) m (selTable w)) (hf : Unary.Row w f) (hj : j < w) :
    select w m (Unary.chunk w f (2*w) 0) j = f j := by
  rw [select,hm _ (pair_lt (Unary.chunk_lt w f (2*w) 0) hj),selTable,pack,pair_fst hj,
    pair_snd hj,Int.toNat_natCast,selectVal_ok hf hj]

theorem select_fields {w m : Nat} (h : 2*w < m) : Unsigned (selTable w) (selWords w) m := by
  apply unsigned_pack; intro x _ j _
  exact uint (Nat.lt_of_le_of_lt (selectVal_bound w x j) h)

end RangeMode.Contour
