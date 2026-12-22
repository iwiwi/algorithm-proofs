module

public import RangeMode.ConcreteField

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def fillStep (row : Bool) :=
  emitValue row ;;ₘ grow row ;;ₘ set 9 (R 9 + K 1)

def fill (row : Bool) :=
  set 9 (K 0) ;;ₘ set 13 (K 0) ;;ₘ set 14 (K 0) ;;ₘ
  loop (R 9) (R 5) (fillStep row) ;;ₘ
  (if row then emitValue row else skip)

structure Filling (A : List Nat) (g b : Nat) (row : Bool) (q p : Nat)
    (r m : Tape) (j : Nat) (a v : Tape) : Prop where
  regs : Keep 9 r a
  mem : Keep p m v
  id : a 9 = j
  dest : a 10 = p
  count : a 13 = quantity A row q (j*2^b)
  upto : a 14 = j*2^b
  arg : a 16 = q
  written : RowPart v p j (atGrid A row (2^g) (2^b) q)

theorem fill_step {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {r : Tape} (hr : Params A.length g b L r)
    {p q row j a v} (hp : 5*A.length ≤ p) (hp' : p ≤ 32*A.length)
    (hj : j < 2^g) (hs : Filling A g b row q p r m j a v) :
    ∃ u w, Filling A g b row q p r m (j+1) u w ∧
      Exec (cap A.length) (fillStep row) a v u w (4+7*2^b) := by
  let w := put v (p+j) (atGrid A row (2^g) (2^b) q j)
  have kw : Keep p m w := hs.mem.edit _ _ (by omega)
  have hpa := hr.keep hs.regs
  have hg := h.small
  have hn := h.hn
  have ew : Exec (cap A.length) (emitValue row) a v a w 2 :=
    emitValue_spec (by unfold cap; omega) hpa.2.2.1 hs.id hs.dest hs.count row
  obtain ⟨u,ku,h16,h14,h13,eu⟩ := grow_spec h (pos_keep hm kw hp)
    hpa hj hs.id hs.arg row hs.upto hs.count
  have hu := (ku.eq 9).trans hs.id
  refine ⟨put u 9 (j+1),w,⟨(hs.regs.chain ku).edit 9 _,kw,by simp [put],
    (ku.eq 10).trans hs.dest,h13,h14,h16,hs.written.next⟩,
    (ew.seq (eu.seq (assign ?_))).le (by omega)⟩
  unfold cap; msimp <;> omega

theorem fill_time {n g b L} (h : Linear.Scale n g b L) :
    1+(1+(1+((1+(2^g-0)*(1+(4+7*2^b)))+2))) ≤ 30*n := by
  have hn := h.hn
  have hs := h.small.1
  have hp : 2^g*2^b ≤ 2*n := by rw [Nat.mul_comm,h.product]; exact h.high
  rw [Nat.sub_zero,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2^g) 7]
  omega

end RangeMode.Concrete
