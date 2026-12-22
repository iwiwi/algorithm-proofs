module

public import RangeMode.JumpTwo

@[expose] public section

namespace RangeMode.Jump
open Probe Packed Thin Digits Deep

/-- Each key row reaches its final frequency at Q. Rows after d
are identically zero. -/
structure MatrixRows (d Q : Nat) (P : Prefixes) : Prop where
  qp : 0 < Q
  mono : ∀ k i j, i ≤ j → P k i ≤ P k j
  init : ∀ k, P k 0 = 0
  tail : ∀ k i, Q ≤ i → P k i = P k Q
  pad : ∀ k i, d ≤ k → P k i = 0

def offset (Q : Nat) (P : Prefixes) (k : Nat) := total k (fun a => P a Q)
def flat (Q : Nat) (P : Prefixes) : Vec := fun z => offset Q P (z/Q) + P (z/Q) (z%Q)

theorem offset_mono (Q : Nat) (P : Prefixes) {k u : Nat} (hu : k ≤ u) :
    offset Q P k ≤ offset Q P u := by
  induction u with
  | zero => simp only [show k = 0 by omega, Nat.le_refl]
  | succ u ih =>
    by_cases he : k = u+1
    · rw [he]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem offset_succ (Q : Nat) (P : Prefixes) (k : Nat) :
    offset Q P (k+1) = offset Q P k + P k Q := rfl

namespace MatrixRows

variable {d Q : Nat} {P : Prefixes}

theorem beyond (h : MatrixRows d Q P) {k : Nat} (hk : d ≤ k) :
    offset Q P k = offset Q P d := by
  induction k with
  | zero => rw [show d = 0 by omega]
  | succ k ih =>
    by_cases hu : d = k+1
    · rw [hu]
    have hl : d ≤ k := by omega
    rw [offset_succ,h.pad k _ hl,Nat.add_zero,ih hl]

theorem flat_at (_h : MatrixRows d Q P) (k : Nat) {i : Nat} (hi : i < Q) :
    flat Q P (pair Q k i) = offset Q P k + P k i := by
  rw [flat,pair_fst hi,pair_snd hi]

theorem flat_start (h : MatrixRows d Q P) (k : Nat) :
    flat Q P (k*Q) = offset Q P k := by
  simpa only [pair,Nat.add_zero,h.init] using h.flat_at k h.qp

theorem limit (h : MatrixRows d Q P) (z : Nat) : flat Q P z ≤ offset Q P (z/Q+1) := by
  rw [flat,offset_succ]
  exact Nat.add_le_add_left (h.mono _ _ _ (Nat.le_of_lt (Nat.mod_lt _ h.qp))) _

theorem bounded (h : MatrixRows d Q P) : BoundedRow (flat Q P) (offset Q P d) := by
  constructor
  · intro i j hij
    have hq : i/Q ≤ j/Q := Nat.div_le_div_right hij
    by_cases he : i/Q = j/Q
    · have hi := Nat.div_add_mod' i Q
      have hj := Nat.div_add_mod' j Q
      rw [he] at hi
      rw [flat,flat,he]
      exact Nat.add_le_add_left (h.mono _ _ _ (by omega)) _
    · exact Nat.le_trans (h.limit i) (Nat.le_trans (offset_mono _ _ (show i/Q+1 ≤ j/Q by omega))
        (Nat.le_add_right _ _))
  · intro i
    apply Nat.le_trans (h.limit i)
    by_cases hi : d ≤ i/Q+1
    · exact Nat.le_of_eq (h.beyond hi)
    exact offset_mono _ _ (by omega)

theorem flat_end (h : MatrixRows d Q P) {pages t : Nat} (hp : pages*t*t = d*Q) :
    flat Q P (pages*t*t) = offset Q P d := by rw [hp,h.flat_start]

end MatrixRows

end RangeMode.Jump
