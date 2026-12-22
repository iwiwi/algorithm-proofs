module

public import RangeMode.ConcreteBits

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def powLoop :=
  loop (K 0) (R 6) (set 5 (R 5 + R 5) ;;ₘ set 6 (R 6 - K 1))

def makeGrid :=
  set 6 ((R 4 + R 6 - K 1) / K 2) ;;ₘ set 5 (K 1) ;;ₘ powLoop

def sizes := set 6 (R 3 / R 5) ;;ₘ set 7 ((K 2 * R 5) / R 4 + K 1)

def setup := bits 4 3 0 ;;ₘ bits 6 5 4 ;;ₘ makeGrid ;;ₘ sizes

theorem powLoop_spec {n d x : Nat} {r m : Tape} (hn : 0 < n)
    (hx : 0 < x) (hb : x*2^d ≤ 2*n)
    (h5 : r 5 = x) (h6 : r 6 = d) :
    ∃ u, Keep 5 r u ∧ u 5 = x*2^d ∧ Exec (cap n) powLoop r m u m (1+3*d) := by
  induction d generalizing x r with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one]
    exact ⟨r,Keep.self _ _,h5,last (by unfold cap; msimp <;> omega)⟩
  | succ d ih =>
    let v := put (put r 5 (x+x)) 6 d
    have kv : Keep 5 r v := ((Keep.self r 5).edit 5 _).edit 6 _
    have he : x*2^(d+1) = (x+x)*2^d := by rw [Nat.pow_succ,← Nat.mul_assoc,Nat.add_mul]; omega
    rw [he] at hb ⊢
    have hd : d+1 < 2^(d+1) := Nat.lt_two_pow_self
    have hh := Nat.le_mul_of_pos_left (2^(d+1)) hx
    rw [he] at hh
    have hm := Nat.le_mul_of_pos_right (x+x) (Nat.pow_pos (by decide : 0 < 2) (n := d))
    obtain ⟨u,ku,hu,eu⟩ := ih (r := v) (by omega) hb (by simp [v,put]) (by simp [v,put])
    refine ⟨u,kv.chain ku,hu,(again ?_
      (Exec.seq (assign (z := x+x) ?_) (assign (z := d) ?_)) eu).le (by omega)⟩
    all_goals unfold cap; msimp <;> omega

theorem makeGrid_spec {n g b L : Nat} {r m : Tape} (h : Linear.Scale n g b L)
    (hg : g = Linear.grid L) (h4 : r 4 = L) (h6 : r 6 = L.log2+1) :
    ∃ u, Keep 5 r u ∧ u 5 = 2^g ∧ Exec (cap n) makeGrid r m u m (3+3*g) := by
  let v := put (put r 6 g) 5 1
  have kv : Keep 5 r v := ((Keep.self r 5).edit 6 _).edit 5 _
  obtain ⟨u,ku,hu,eu⟩ := powLoop_spec (m := m) (r := v) (d := g) (x := 1) h.hn
    (by decide) (by rw [Nat.one_mul]; exact h.small.1) (by simp [v,put]) (by simp [v,put])
  rw [Nat.one_mul] at hu
  have hn := h.hn
  have hl := h.hl
  have hb := h.small
  have ht := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (Nat.ne_of_gt hl))
  unfold Linear.grid at hg
  refine ⟨u,kv.chain ku,hu,(Exec.seq (assign (z := g) ?_) (.seq (assign (z := 1) ?_) eu)).le
    (by omega)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
