module

public import RangeMode.ClipCode

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Panel

def pages (z : Panel) := z.H/z.t+1
def raw (z : Panel) (S : Mask) (i : Nat) := maskWord z.t fun u => S (i*z.t+u)
def dir (z : Panel) (S : Mask) :=
  append z.pages (fun i => weight (i*z.t) S) (fun i => z.raw S i)
def listWords (z : Panel) (S : Mask) := z.pages+(z.pages+z.count S)
def writeList (z : Panel) (S : Mask) :=
  append z.pages (fun i => weight (i*z.t) S)
    (append z.pages (fun i => z.raw S i) fun j => z.encode S j)
def readRank (z : Panel) (m lut : Mem) (v : Nat) :=
  (m (v/z.t)).toNat + Jump.pop z.t lut ((view m z.pages) (v/z.t)).toNat (v%z.t)
def get (z : Panel) (m lut : Mem) (v : Nat) :=
  v/z.q.n + z.readRank m lut v/z.q.a
def fetch (z : Panel) (m : Mem) (j : Nat) :=
  (view (view m z.pages) z.pages j).toNat

theorem compressed {t a : Nat} {m : Mem} (hm : Agrees (Jump.cells t) m (Jump.table t))
    (ha : a < t) (S : Mask) :
    Jump.pop t m (maskWord t S) a = weight a S := by
  rw [Jump.pop]
  have hh := pack_at hm (maskWord_lt t S) _ ha
  refine Eq.trans (congrArg Int.toNat hh) ?_
  rw [Int.toNat_natCast]
  exact total_congr fun i hi => congrArg bit (maskWord_at (Nat.lt_trans hi ha) _)

theorem get_eq {z : Panel} {S : Mask} {m lut : Mem}
    (hm : Agrees (z.listWords S) m (z.writeList S))
    (ht : Agrees (Jump.cells z.t) lut (Jump.table z.t))
    {v : Nat} (hv : v < z.H) : z.get m lut v = z.group S v := by
  have hi : v/z.t < z.pages := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hv))
  have h : z.readRank m lut v = weight v S := by
    rw [readRank,left_part hm _ hi,left_part (right_part hm) _ hi,Int.toNat_natCast,
      Int.toNat_natCast,raw,compressed ht (Nat.mod_lt _ z.tp)]
    unfold weight
    rw [← Mix.total_plus,Nat.div_add_mod']
  rw [get,h]; rfl

theorem fetch_eq {z : Panel} {S : Mask} {m : Mem}
    (hm : Agrees (z.listWords S) m (z.writeList S))
    {j : Nat} (hj : j < z.count S) : z.fetch m j = z.encode S j := by
  rw [fetch,right_part (right_part hm) _ hj,Int.toNat_natCast]

end Panel

end RangeMode.Clip
