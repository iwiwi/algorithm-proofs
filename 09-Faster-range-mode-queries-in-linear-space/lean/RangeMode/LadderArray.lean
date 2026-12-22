module

public import RangeMode.LadderJoined

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

/-- Variable sized segments with one start word each. -/
def concat (w : Nat → Nat) (f : Nat → Mem) : Nat → Mem
  | 0 => fun _ => 0
  | n+1 => append (total n w) (concat w f n) (f n)

def storage (n : Nat) (w : Nat → Nat) := n+total n w
def assemble (n : Nat) (w : Nat → Nat) (f : Nat → Mem) : Mem :=
  append n (fun i => total i w) (concat w f n)
def atIndex (n : Nat) (m : Mem) (i : Nat) : Mem := view (view m n) (m i).toNat

theorem concat_ok {n i : Nat} {m : Mem} {w : Nat → Nat} {f : Nat → Mem}
    (hm : Agrees (total n w) m (concat w f n)) (hi : i < n) :
    Agrees (w i) (view m (total i w)) (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,concat] at hm
    by_cases h : i = n
    · subst i; exact right_part hm
    · exact ih (left_part hm) (by omega)

theorem index_ok {n i : Nat} {m : Mem} {w : Nat → Nat} {f : Nat → Mem}
    (hm : Agrees (storage n w) m (assemble n w f)) (hi : i < n) :
    Agrees (w i) (atIndex n m i) (f i) := by
  rw [atIndex,left_part hm i hi,Int.toNat_natCast]
  exact concat_ok (right_part hm) hi

/-- Stop after the last too-small estimate, or use the fine shelf
if the estimate was too small even at the final layer. -/
def pick (F : Nat → Nat) (h : Nat) : Nat → Work Nat
  | 0 => ⟨0,4⟩
  | n+1 => if 4*h < F n then ⟨n+1,32⟩ else Work.charge 32 (pick F h n)

theorem pick_ok (F : Nat → Nat) (h n : Nat) :
    let v := pick F h n
    v.time ≤ 4+32*n ∧ v.val ≤ n ∧ (0 < v.val → 4*h < F (v.val-1)) ∧ (v.val < n → F v.val ≤ 4*h) := by
  induction n with
  | zero => simp [pick]
  | succ n ih =>
    dsimp only at ih
    rw [pick]; split
    · dsimp only; rw [Nat.add_sub_cancel]; omega
    · dsimp only [Work.charge]
      refine ⟨by omega,by omega,ih.2.2.1,?_⟩
      intro _
      by_cases hh : (pick F h n).val = n
      · rw [hh]; omega
      · exact ih.2.2.2 (by omega)

end RangeMode.Ladder
