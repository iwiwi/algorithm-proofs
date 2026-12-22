module

public import RangeMode.AgUnbounded

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed

namespace Monitor

def candidate (w h j : Nat) : Tape := fun i => if i<h then lane (2^w) j i else 0

theorem candidate_small (w h j : Nat) : Small w (candidate w h j) := by
  intro i
  unfold candidate; split
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  exact Nat.pow_pos (by decide)

theorem candidate_pad (w h j i : Nat) (hi : h≤i) :
    candidate w h j i=0 := ite_eq_right (Nat.not_lt.mpr hi)

theorem candidate_zero (w h i : Nat) : candidate w h 0 i=0 := by
  simp [candidate,lane]

theorem represents {m : Tape} {w h : Nat} (hh : Small w m) (hp : ∀ i, h≤i → m i=0) :
    ∃ j<(2^w)^h, candidate w h j=m := by
  have hf (i : Nat) (_ : i<h) := hh i
  refine ⟨_,encode_lt hf,?_⟩
  funext i
  rcases Nat.lt_or_ge i h with hi|hi
  · exact (ite_eq_left hi).trans (read_lane hf hi)
  exact (candidate_pad _ _ _ i hi).trans (hp i hi).symm

theorem roll (b j n : Nat) :
    (∀ i<n, lane b j i=0) ↔ b^n ∣ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (∀ i<n+1, lane b j i=0) ↔ (∀ i<n, lane b j i=0) ∧ lane b j n=0 := by
      constructor
      · exact fun h => ⟨fun _ hi => h _ (by omega),h n (by omega)⟩
      rintro ⟨hp,hn⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact hp _ h
      exact hn
    rw [he,ih,lane,Nat.pow_succ,← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => (Nat.dvd_div_iff_mul_dvd h.1).mp h.2,
      fun h => by
        have hd := Nat.dvd_trans (Nat.dvd_mul_right ..) h
        exact ⟨hd,(Nat.dvd_div_iff_mul_dvd hd).mpr h⟩⟩

def carryIn (w h j i : Nat) :=
  every i (fun k => decide (candidate w h (j+1) k=0))

theorem tick_digit (w h j i : Nat) (hi : i<h) :
    (if carryIn w h j i then Op.apply .add w (candidate w h j i) 1 else candidate w h j i) =
      candidate w h (j+1) i := by
  have he : carryIn w h j i ↔ (2^w)^i∣j+1 := by
    rw [carryIn,every_iff,←roll]
    exact forall_congr' fun k => forall_congr' fun hk => by
      rw [decide_eq_true_eq,candidate,ite_eq_left (Nat.lt_trans hk hi)]
  simp only [he,candidate,ite_eq_left hi,lane,Nat.succ_div]
  split
  · simp [Op.apply,Nat.mod_add_mod]
  simp

theorem least {b : Nat} (p : Nat → Prop) (h : ∃ j<b, p j) :
    ∃ j<b, p j ∧ ∀ k<j, ¬p k := by
  induction b with
  | zero => simp at h
  | succ b ih =>
    by_cases he : ∃ j<b, p j
    · obtain ⟨j,hj,hp⟩ := ih he
      exact ⟨j,by omega,hp⟩
    obtain ⟨j,hj,hp⟩ := h
    exact ⟨j,hj,hp,fun k hk hv => he ⟨k,by omega,hv⟩⟩

end Monitor

end RangeMode.AG
