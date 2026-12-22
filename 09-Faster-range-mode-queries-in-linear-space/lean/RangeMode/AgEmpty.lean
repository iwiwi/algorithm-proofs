module

public import RangeMode.AgCapped

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Unary Digits

theorem const_rank (t : Nat) {j : Nat} (hj : j≤2*t) : rank t (fun _ => t) j=j-t := by
  induction j with
  | zero => simp [rank]
  | succ j ih =>
    rw [rank,ih (by omega)]; dsimp only; split <;> omega

theorem ones_chunk (t k j : Nat) (hj : t≤j) (hk : j+k≤2*t) :
    chunk t (fun _ => t) k j=2^k-1 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [chunk,const_rank _ (show j+1≤2*t by omega),const_rank _ (show j≤2*t by omega),
      ih _ (by omega) (by omega),Nat.pow_succ]
    have : 0<2^k := Nat.pow_pos (by decide)
    omega

theorem zero_chunk (t k j : Nat) (hj : j+k=t) :
    chunk t (fun _ => t) (k+t) j=2^k*(2^t-1) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_add,Nat.pow_zero,Nat.one_mul,ones_chunk _ _ _ (by omega) (by omega)]
  | succ k ih =>
    rw [Nat.succ_add,chunk,const_rank _ (show j+1≤2*t by omega),
      const_rank _ (show j≤2*t by omega),ih _ (by omega),Nat.pow_succ',Nat.mul_assoc]
    omega

theorem zero_lanes (b n : Nat) : Packed.encode b n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Packed.encode,ih,Nat.mul_zero]

theorem empty_code (p : Sift.Format) :
    p.code []=2^p.t*(2^p.t-1)*p.low := by
  have hx : p.top []=fun _ => p.t := by
    funext i
    simp [Sift.Format.top,Sift.Format.cell,Sift.Format.n,Nat.mul_div_cancel _ p.hb]
  have hz : p.rest []=fun _ => 0 := by
    funext i; simp [Sift.Format.rest,Sift.Format.cell,Sift.Format.n]
  rw [Sift.Format.code,Sift.Format.bits,hx,hz,zero_lanes,Nat.two_mul,zero_chunk _ p.t 0
    (Nat.zero_add _)]
  simp [Digits.pair]

variable {I : Type} {e : Env I} {p : I → Sift.Format}

theorem format_size (he : Room e) (ha : Know e (fun i => (p i).a))
    (ht : Know e (fun i => (p i).t)) (hl : Addr e (fun i => (p i).low)) :
    Addr e (fun i => (p i).size) :=
  ((ha.capSum he.one he).mul ((he.two.capProduct ht he).exp he) he).mul hl he

theorem format_blank (he : Room e) (ht : Know e (fun i => (p i).t))
    (hl : Addr e (fun i => (p i).low)) (hw : Word e (fun i => (p i).size)) :
    Know e (fun i => (p i).code []) := by
  have hu : Word e (fun i => 2^(p i).t) := hw.le (fun i =>
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : (p i).t≤2*(p i).t))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (p i).a))
        (Nat.le_mul_of_pos_right _ (p i).lp)))
  have hy := ht.pow hu
  exact (((hy.capProduct (hy.sub he.one) he).mul hl he).congr
    (fun _ => (empty_code _).symm)).know
    (fun i => Nat.lt_trans (p i).empty_lt (hw i))

end RangeMode.AG
