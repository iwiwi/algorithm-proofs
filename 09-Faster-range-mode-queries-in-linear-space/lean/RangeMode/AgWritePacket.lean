module

public import RangeMode.AgWriteMask

@[expose] public section

namespace RangeMode.AG
open RAM

open Thin Packet Tensor Digits

theorem image_get (b : Base) (s d : Nat) (x : Mem) (cs : List (List Bool))
    {j y : Nat} (hj : j<cs.length) (hy : y<d) :
    b.image s d x cs (pair d j y)=b.write s x (cs.getD j []) y := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero => simp [Base.image,Thin.append,pair,hy]
    | succ j =>
      have he : pair d (j+1) y=d+pair d j y := by rw [pair,Nat.succ_mul,pair]; omega
      rw [Base.image,Thin.append,he,ite_eq_right (by omega),Nat.add_sub_cancel_left,ih (by simpa using hj)]
      rfl

theorem packet_cell (b : Base) (k s : Nat) (x : Mem) {j y : Nat}
    (hj : j<2^k) (hy : y<b.stride k s) :
    b.build k s x (pair (b.stride k s) j y)=b.write s x (maskAt k j) y :=
  image_get _ _ _ _ _ (by rw [num_masks]; exact hj) hy

theorem packet_agrees (b : Base) (k s : Nat) (x : Mem) :
    Agrees (b.space k s)
      (pack (b.stride k s) (fun j => b.write s x (maskAt k j))) (b.build k s x) := by
  intro i hi
  have hp : 0<b.stride k s := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  have he := packet_cell b k s x ((Nat.div_lt_iff_lt_mul hp).mpr hi) (Nat.mod_lt i hp)
  rw [Rule.pair_eta] at he
  exact he.symm

def packetSetup (b : Base) (k : Nat) := 2^k*maskWork b k

variable {I : Type} {e : Env I} {b : Base} {k s : I → Nat} {u : I → List Nat} {v : I → Mem}

theorem PacketSpec.write (h : PacketSpec e b u k s)
    (hv : Values e (fun i => b.raw^k i) v (fun i => steps (k i) (k i)))
    (hw : ∀ i, ∀ z<b.space (k i) (s i),
      2*(b.build (k i) (s i) (v i) z).natAbs<2^(e.a i).w) :
    Writes e (fun i => b.space (k i) (s i)) (fun i => b.build (k i) (s i) (v i))
      (fun i => packetSetup b (k i)) (fun i => 4*b.raw^k i+1) := by
  apply Writes.congr _ (fun _ => packet_agrees _ _ _ _)
  apply Writes.times (t:=fun i => maskWork b (k i)) (h.K.pow h.codes)
    (fun _ => Nat.lt_of_lt_of_le (Nat.pow_pos b.raw_pos) (mask_raw _ _))
  intro J g f j hf hj hl
  apply Mask.write ⟨h.pull hf,hj,hl⟩ (hv.pull hf)
  intro i z hz
  rw [←packet_cell b _ _ _ (hl i) hz,hf.same]
  exact hw _ _ (pair_lt (hl _) hz)

end RangeMode.AG
