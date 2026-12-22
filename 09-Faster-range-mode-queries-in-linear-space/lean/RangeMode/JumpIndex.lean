module

public import RangeMode.JumpFlat

@[expose] public section

namespace RangeMode.Jump
open Probe Packed Thin Digits Deep

def writeRows (Q pages t : Nat) (P : Prefixes) : Mem := write pages t (flat Q P)

def get (d Q pages t : Nat) (m : Mem) : Prefixes :=
  fun k i => if d ≤ k then 0 else
    read pages t m (pair Q k (min i Q)) - read pages t m (k*Q)

theorem get_eq {d Q n pages t : Nat} {P : Prefixes} {m : Mem}
    (h : MatrixRows d Q P) (hp : pages*t*t = d*Q)
    (hn : offset Q P d ≤ n)
    (hm : Agrees (words n pages t) m (writeRows Q pages t P)) :
    get d Q pages t m = P := by
  have hs : words (offset Q P d) pages t ≤ words n pages t := by
    unfold words size; omega
  have hu := read_eq h.bounded (h.flat_end hp) (m := m)
    (fun i hi => hm i (Nat.lt_of_lt_of_le hi hs))
  funext k i
  rw [get]
  split
  · exact (h.pad k _ (by assumption)).symm
  · rw [hu,hu,h.flat_start]
    by_cases hi : i < Q
    · rw [Nat.min_eq_left (by omega),h.flat_at k hi,Nat.add_sub_cancel_left]
    · rw [Nat.min_eq_right (by omega),pair,← Nat.succ_mul,h.flat_start,offset_succ,
        Nat.add_sub_cancel_left,h.tail k i (by omega)]

def lookup (d Q pages t : Nat) (m : Mem) (k i : Nat) : Work Nat :=
  ⟨get d Q pages t m k i,288⟩

theorem lookup_ok {d Q n pages t : Nat} {P : Prefixes} {m : Mem}
    (h : MatrixRows d Q P) (hp : pages*t*t = d*Q)
    (hn : offset Q P d ≤ n) (hm : Agrees (words n pages t) m (writeRows Q pages t P)) (k i : Nat) :
    (lookup d Q pages t m k i).val = P k i ∧ (lookup d Q pages t m k i).time = 288 :=
  ⟨congrFun (congrFun (get_eq h hp hn hm) k) i,rfl⟩

theorem words_eq (n pages t : Nat) :
    words n pages t = 1+2^t*t+pages+6*n := by rw [words,cells,size]; omega

end RangeMode.Jump
