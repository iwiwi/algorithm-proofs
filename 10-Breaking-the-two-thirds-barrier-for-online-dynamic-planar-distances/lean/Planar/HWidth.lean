module
public import Planar.HPacked

@[expose] public section

namespace Planar.SCPU.Heap
open Target
variable {D E n h b P K : Nat} {v : Device} {p : Cmd}

theorem log_words (t : P ≤ n^b*(n.log2+2)^h) (D E : Nat) :
    wordRange P D E n < 2^((b+h+D+E+8)*(n.log2+2)) := by
  let l := n.log2+2
  let z := 2^l
  let a := b+h+D+E+1
  have pos : 0 < z := Nat.pow_pos (by decide)
  have one : 1 ≤ z^a := Nat.pow_pos pos
  have v : n ≤ z := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have r : l ≤ z := Nat.le_of_lt Nat.lt_two_pow_self
  have p : P ≤ z^a := by
    apply Nat.le_trans t
    apply Nat.le_trans _ (Nat.pow_le_pow_right pos (show b+h ≤ a by unfold a;omega))
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left v _) (Nat.pow_le_pow_left r _)
  have u : D ≤ z^D := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by exact Nat.le_self_pow (by unfold l;omega) _) _)
  have d : D*n ≤ z^a := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right pos (show D+1 ≤ a by unfold a;omega))
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul u v
  have q : n^E ≤ z^a := Nat.le_trans (Nat.pow_le_pow_left v _)
    (Nat.pow_le_pow_right pos (by unfold a;omega))
  have j : n ≤ z^a := Nat.le_trans v (Nat.le_self_pow (by unfold a;omega) _)
  have m : 128 ≤ z^7 := Nat.pow_le_pow_left (show 2 ≤ z from Nat.le_self_pow (by unfold l;omega) 2) 7
  have k := Nat.mul_le_mul_left (z^a) m
  have eq : 2^((b+h+D+E+8)*(n.log2+2)) = z^a*z^7 := by
    rw [Nat.mul_comm,Nat.pow_mul,←Nat.pow_add]
  unfold wordRange;rw [eq];omega

def InDevice (v : Device) (p : Cmd) := p = v.p.init ∨ p = v.p.change ∨ p = v.p.ask

theorem InDevice.size (d : InDevice v p) : codeSize p ≤ codeWords v.p := by
  unfold codeWords;rcases d with h|h|h <;> rw [h] <;> omega

theorem Device.fits {n P : Nat} (u : v.words n ≤ P) (d : InDevice v p) :
    working (v.cap n) + codeSize p ≤ P ∧
      (book p).length ≤ P ∧ 2*v.cap n+2 ≤ P ∧ v.exponent ≤ P := by
  have w := word_count (v.cap n)
  have z := d.size
  have g := book_size p
  unfold words at u;unfold arrays at u w;omega

end Planar.SCPU.Heap
