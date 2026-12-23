module

public import Inv.Pack
public import Inv.Machine

@[expose] public section
namespace Inv

open RAM

/-- Logical packet i. The final packet may be empty. -/
def packet (B : Nat) (xs : List Nat) (i : Nat) := (xs.drop (i*B)).take B

theorem packet_length (B : Nat) (xs : List Nat) (i : Nat) :
    (packet B xs i).length = min B (xs.length - i*B) := by
  rw [packet, List.length_take, List.length_drop]

theorem packet_le (B : Nat) (xs : List Nat) (i : Nat) : (packet B xs i).length ≤ B := by
  rw [packet_length]; omega

theorem packet_step (B : Nat) (xs : List Nat) (i : Nat) :
    xs.take ((i+1)*B) = xs.take (i*B) ++ packet B xs i := by
  rw [Nat.succ_mul, List.take_add]
  rfl

/-- Full and partial packets. There is an extra zero packet on an exact boundary. -/
def Holds (R B : Nat) (m : Tape) (base : Nat) (xs : List Nat) : Prop :=
  ∀ i, i*B ≤ xs.length → m (base+i) = pack R (packet B xs i)

variable {R B : Nat} {xs ys : List Nat} {m m' : Tape} {base : Nat}

theorem Holds.empty (hB : 0 < B) (hm : m base = 0) : Holds R B m base [] := by
  intro i hi
  have h : i = 0 := by
    apply Classical.byContradiction; intro hn
    have := Nat.mul_pos (Nat.pos_of_ne_zero hn) hB
    simp at hi
    omega
  subst i
  simpa [pack, packet] using hm

theorem Holds.congr (hc : Holds R B m base xs) (hB : 0 < B)
    (he : ∀ i, i ≤ xs.length → m' (base+i) = m (base+i)) : Holds R B m' base xs := by
  intro i hi
  have h : i ≤ i*B := Nat.le_mul_of_pos_right i hB
  rw [he i (by omega), hc i hi]

theorem Holds.move (hc : Holds R B m base xs) {dst : Nat}
    (he : ∀ i, i*B ≤ xs.length → m' (dst+i) = m (base+i)) : Holds R B m' dst xs :=
  fun i hi => (he i hi).trans (hc i hi)

theorem tail_len (_hB : 0 < B) (xs : List Nat) :
    (xs.drop (xs.length/B*B)).length = xs.length%B := by
  rw [List.length_drop, Nat.mul_comm, Nat.mod_eq_sub_mul_div]

theorem Holds.tail (hc : Holds R B m base xs) (hB : 0 < B) :
    m (base + xs.length/B) = pack R (xs.drop (xs.length/B*B)) := by
  have he : xs.length/B*B ≤ xs.length := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  rw [hc _ he, packet, List.take_of_length_le]
  rw [tail_len hB]
  exact Nat.le_of_lt (Nat.mod_lt _ hB)

/-- A bounded intermediate before storing its quotient and remainder in adjacent cells. -/
def joinWord (R B : Nat) (m : Tape) (base len v : Nat) : Nat :=
  m (base+len/B) + R^(len%B)*v

theorem Holds.join (hc : Holds R B m base xs) (hB : 0 < B) (ys : List Nat) :
    joinWord R B m base xs.length (pack R ys) =
      pack R (xs.drop (xs.length/B*B) ++ ys) := by
  rw [pack_append, tail_len hB, joinWord, hc.tail hB]

theorem Holds.join_lt (hc : Holds R B m base xs) (hR : 0 < R) (hB : 0 < B)
    (hx : Digits R xs) (hy : Digits R ys) (hl : ys.length ≤ B) :
    joinWord R B m base xs.length (pack R ys) < R^(B+B) := by
  rw [hc.join hB]
  apply ((hx.drop _).append hy).pack_bound hR
  rw [List.length_append, tail_len hB]
  have := Nat.mod_lt xs.length hB
  omega

/-- The two stores, including the case of a wholly unused second cell. -/
def spill (m : Tape) (i w D : Nat) : Tape := put (put m i (w%D)) (i+1) (w/D)

theorem append_packet_before {i : Nat} (hi : (i+1)*B ≤ xs.length) (ys : List Nat) :
    packet B (xs ++ ys) i = packet B xs i := by
  rw [Nat.succ_mul] at hi
  rw [packet, packet, List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  rw [List.length_drop]
  omega

theorem Holds.push (hc : Holds R B m base xs) (hR : 0 < R) (hB : 0 < B)
    (hx : Digits R xs) (hy : Digits R ys) (hl : ys.length ≤ B) :
    Holds R B (spill m (base+xs.length/B)
      (joinWord R B m base xs.length (pack R ys)) (R^B)) base (xs ++ ys) := by
  rw [hc.join hB]
  let j := xs.length/B
  change Holds R B (spill m (base+j) (pack R (xs.drop (j*B) ++ ys)) (R^B)) base (xs ++ ys)
  have hd : j*B ≤ xs.length := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hr : xs.length < (j+1)*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self j)
  have hz := (hx.drop (j*B)).append hy
  intro i hi
  rw [List.length_append] at hi
  by_cases ha : i < j
  · have he : (i+1)*B ≤ xs.length := Nat.le_trans (Nat.mul_le_mul_right B ha) hd
    rw [append_packet_before he]
    rw [Nat.succ_mul] at he
    simp [spill, put, show base+i ≠ base+j+1 by omega, show i ≠ j by omega, hc i (by omega)]
  by_cases hb : i = j
  · subst i
    rw [packet, List.drop_append_of_le_length hd, hz.pack_take hR]
    simp [spill, put]
  have he : i = j+1 := by
    apply Classical.byContradiction; intro hn
    have h := Nat.mul_le_mul_right B (show j+2 ≤ i by omega)
    rw [Nat.succ_mul] at h
    omega
  subst i
  rw [packet, Nat.succ_mul, ← List.drop_drop, List.drop_append_of_le_length hd,
      List.take_of_length_le, hz.pack_drop hR]
  · simp [spill, put, Nat.add_assoc]
  rw [List.length_drop, List.length_append, List.length_drop]
  rw [Nat.succ_mul] at hr
  omega

theorem spill_out {i j w D : Nat} (h : j < i ∨ i+1 < j) :
    spill m i w D j = m j := by
  simp [spill, put, show j ≠ i by omega, show j ≠ i+1 by omega]

end Inv
