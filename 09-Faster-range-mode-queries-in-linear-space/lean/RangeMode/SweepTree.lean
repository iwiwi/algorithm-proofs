module

public import RangeMode.SweepBatch

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Four
open Jump

def words (n pages t : Nat) := 1+(cells t+(pages+(size n+(size n+(size n+size n)))))

def write (pages t : Nat) (f : Vec) : Mem :=
  let j := coarse t f
  let k := coarse t j
  let h := coarse t k
  let v := coarse t h
  let n := v pages
  append 1 (fun _ => n)
    (append (cells t) (table t)
      (append pages (fun j => v j)
        (append (size n) (layer pages t h) (append (size n) (layer (pages*t) t k)
          (append (size n) (layer (pages*t*t) t j) (layer (pages*t*t*t) t f))))))

def read (pages t : Nat) (m : Mem) (i : Nat) :=
  let n := (m 0).toNat
  let tab := view m 1
  let top := view tab (cells t)
  let a := view top pages
  let b := view a (size n)
  let c := view b (size n)
  let d := view c (size n)
  if pages*t*t*t*t ≤ i then n
  else refineAt t n tab d i (refineAt t n tab c (i/t)
    (refineAt t n tab b (i/t/t) (refineAt t n tab a (i/t/t/t) (top (i/t/t/t/t)).toNat)))

theorem read_eq {n pages t : Nat} {f : Vec} {m : Mem} (hf : BoundedRow f n)
    (hend : f (pages*t*t*t*t) = n) (hm : Agrees (words n pages t) m (write pages t f))
    (i : Nat) : read pages t m i = f i := by
  have hj : coarse t (coarse t (coarse t (coarse t f))) pages = n := hend
  simp only [write,hj] at hm
  have he : (m 0).toNat = n := by rw [left_part hm _ (by decide),Int.toNat_natCast]
  simp only [read,he]
  split
  · rename_i hl
    have := hf.mono _ _ hl; have := hf.cap i; omega
  · rename_i hl
    have hi : i < pages*t*t*t*t := by omega
    have ht : 0 < t := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
    have hu := (Nat.div_lt_iff_lt_mul ht).mpr hi
    have hv := (Nat.div_lt_iff_lt_mul ht).mpr hu
    have hw := (Nat.div_lt_iff_lt_mul ht).mpr hv
    have hx := (Nat.div_lt_iff_lt_mul ht).mpr hw
    have hr := right_part hm
    have hb := right_part hr
    have hc := right_part hb
    have hd := right_part hc
    have he := right_part hd
    rw [left_part hb _ hx,Int.toNat_natCast,
      entry_eq (((hf.coarse t).coarse t).coarse t) hw (left_part hr) (left_part hc),
      entry_eq ((hf.coarse t).coarse t) hv (left_part hr) (left_part hd),
      entry_eq (hf.coarse t) hu (left_part hr) (left_part he)]
    exact entry_eq hf hi (left_part hr) (right_part he)

/-- A conservative charge for four local refinements including
header, mask, lookup table and payload reads on each level. -/
def ask (pages t : Nat) (m : Mem) (i : Nat) : Work Nat := ⟨read pages t m i,256⟩

theorem ask_ok {n pages t : Nat} {f : Vec} {m : Mem} (hf : BoundedRow f n)
    (hend : f (pages*t*t*t*t) = n) (hm : Agrees (words n pages t) m (write pages t f)) (i : Nat) :
    (ask pages t m i).val = f i ∧ (ask pages t m i).time ≤ 256 :=
  ⟨read_eq hf hend hm i,Nat.le_refl _⟩

def writeRows (Q pages t : Nat) (P : Prefixes) : Mem := write pages t (flat Q P)

def get (d Q pages t : Nat) (m : Mem) : Prefixes :=
  fun k i => if d ≤ k then 0 else
    read pages t m (pair Q k (min i Q)) - read pages t m (k*Q)

theorem get_eq {d Q n pages t : Nat} {P : Prefixes} {m : Mem}
    (h : MatrixRows d Q P) (hp : pages*t*t*t*t = d*Q)
    (hn : offset Q P d ≤ n)
    (hm : Agrees (words n pages t) m (writeRows Q pages t P)) :
    get d Q pages t m = P := by
  have hs : words (offset Q P d) pages t ≤ words n pages t := by
    unfold words size; omega
  have hu := read_eq h.bounded (show flat Q P (pages*t*t*t*t) = _ by rw [hp,h.flat_start]) (m := m)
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
  ⟨get d Q pages t m k i,544⟩

theorem lookup_ok {d Q n pages t : Nat} {P : Prefixes} {m : Mem}
    (h : MatrixRows d Q P) (hp : pages*t*t*t*t = d*Q)
    (hn : offset Q P d ≤ n) (hm : Agrees (words n pages t) m (writeRows Q pages t P)) (k i : Nat) :
    (lookup d Q pages t m k i).val = P k i ∧ (lookup d Q pages t m k i).time = 544 :=
  ⟨congrFun (congrFun (get_eq h hp hn hm) k) i,rfl⟩

theorem words_eq (n pages t : Nat) :
    words n pages t = 1+2^t*t+pages+12*n := by rw [words,cells,size]; omega


end Four

end RangeMode.Sweep
