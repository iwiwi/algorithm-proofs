module

public import RangeMode.Unary

@[expose] public section

/-! The two searches over the same packed data. Both are implemented
using shifts, arithmetic, comparisons and word reads. Rows have 2^g+1
entries including column zero. -/
namespace RangeMode.Unary
open Thin

def passed (s w : Nat) (mem : Mem) (one : Bool) (k p : Nat) : Work Bool :=
  if 2*s < p then ⟨true,6⟩
  else
    let a := readRank s w mem p
    ⟨if one then decide (k ≤ a.val) else decide (k ≤ p - a.val), a.time + 12⟩

theorem passed_one {s w k : Nat} {f : Nat → Nat} {mem : Mem}
    (hw : 0 < w) (hm : Agrees (slots s w) mem (write s w f)) (hf : Row s f)
    (hk : k ≤ s) (p : Nat) :
    (passed s w mem true (k+1) p).val = true ↔ k + f k < p := by
  unfold passed
  split
  · have hx := hf.small k hk
    simp only [true_iff]; omega
  · rename_i hp
    simp only [readRank_eq hw (Nat.le_of_not_gt hp) hm, ↓reduceIte,decide_eq_true_eq]
    exact rank_iff hf hk p

theorem passed_zero {s w k : Nat} {f : Nat → Nat} {mem : Mem}
    (hw : 0 < w) (hm : Agrees (slots s w) mem (write s w f))
    (hk : k ≤ s) (p : Nat) :
    (passed s w mem false k p).val = true ↔ k ≤ p - rank s f p := by
  unfold passed
  split
  · have hx := rank_bounds s f p
    simp only [true_iff]; omega
  · rename_i hp
    simp [readRank_eq hw (Nat.le_of_not_gt hp) hm]

theorem passed_time {w : Nat} (hw : 0 < w) (s : Nat) (mem : Mem) (one : Bool) (k p : Nat) :
    (passed s w mem one k p).time ≤ 38+12*w := by
  have hx := readRank_time hw s mem p
  unfold passed
  split <;> dsimp only <;> omega

def lookup (g w : Nat) (mem : Mem) (j : Nat) : Work Nat :=
  let a := Search.boundary (passed (2^g) w mem true (j+1)) (g+2) 0
  ⟨a.val-j,a.time+10⟩

def first (g w : Nat) (mem : Mem) (v : Nat) : Work Nat :=
  let a := Search.boundary (passed (2^g) w mem false v) (g+2) 0
  ⟨a.val+1-v,a.time+10⟩

theorem reach (g : Nat) : 2*2^g < 0+2^(g+2) := by
  have hp : 0 < 2^g := Nat.pow_pos (by decide)
  rw [Nat.pow_add]
  omega

theorem lookup_eq {g w j : Nat} {mem : Mem} {f : Nat → Nat}
    (hw : 0 < w) (hm : Agrees (slots (2^g) w) mem (write (2^g) w f)) (hf : Row (2^g) f)
    (hj : j ≤ 2^g) : (lookup g w mem j).val = f j := by
  have h := passed_one hw hm hf hj
  have hl : (passed (2^g) w mem true (j+1) 0).val = false := by
    have ht := h 0
    simp at ht
    exact ht
  have hu : (passed (2^g) w mem true (j+1) (0+2^(g+2))).val = true := by
    have hm' := hf.small j hj
    have hr := reach g
    exact (h _).mpr (by omega)
  let a := (Search.boundary (passed (2^g) w mem true (j+1)) (g+2) 0).val
  have ht : (passed (2^g) w mem true (j+1) a).val = false ∧
      (passed (2^g) w mem true (j+1) (a+1)).val = true :=
    (Search.boundary_spec hl hu).2.2
  have hx : ¬ j + f j < a := by rw [← h,ht.1]; decide
  have hy := (h _).mp ht.2
  change a - j = f j
  omega

theorem first_spec {g w j v : Nat} {mem : Mem} {f : Nat → Nat}
    (hw : 0 < w) (hm : Agrees (slots (2^g) w) mem (write (2^g) w f)) (hf : Row (2^g) f)
    (hj : j ≤ 2^g) (hv : 0 < v) (hvj : v ≤ f j) :
    let i := (first g w mem v).val
    i ≤ j ∧ v ≤ f i ∧ (∀ k, k < i → f k < v) := by
  have hs := Nat.le_trans hvj (hf.small j hj)
  have h := passed_zero hw hm hs
  have hl : (passed (2^g) w mem false v 0).val = false := by
    have ht := h 0
    simp [Nat.ne_of_gt hv] at ht
    exact ht
  have hu : (passed (2^g) w mem false v (0+2^(g+2))).val = true := by
    rw [passed,ite_eq_left (reach g)]
  let a := (Search.boundary (passed (2^g) w mem false v) (g+2) 0).val
  have ht : (passed (2^g) w mem false v a).val = false ∧
      (passed (2^g) w mem false v (a+1)).val = true :=
    (Search.boundary_spec hl hu).2.2
  have hx : ¬ v ≤ a - rank (2^g) f a := by rw [← h,ht.1]; decide
  have hy := (h _).mp ht.2
  have hb := rank_step (2^g) f a
  let i := a+1-v
  change i ≤ j ∧ v ≤ f i ∧ (∀ k, k < i → f k < v)
  have he : i = rank (2^g) f a := by dsimp [i]; omega
  have ha : i + v = a+1 := by dsimp [i]; omega
  have hr := rank_bounds (2^g) f a
  have hp : ∀ k, k < i → f k < v := by
    intro k hk
    have hh := (rank_iff hf (show i-1 ≤ 2^g by omega) a).mp (by omega)
    have hmono := hf.mono k (i-1) (by omega) (by omega)
    omega
  have hij : i ≤ j := Nat.le_of_not_gt fun hlt => Nat.not_le_of_gt (hp j hlt) hvj
  have hi := rank_iff hf (Nat.le_trans hij hj) (a+1)
  exact ⟨hij, by omega, hp⟩

def selectTime (g w : Nat) := (g+2)*(48+12*w)+12

theorem lookup_time {w : Nat} (hw : 0 < w) (g : Nat) (mem : Mem) (j : Nat) :
    (lookup g w mem j).time ≤ selectTime g w := by
  have h := Search.boundary_time (passed_time hw (2^g) mem true (j+1)) (g+2) 0
  unfold selectTime lookup
  dsimp only
  rw [← Nat.add_assoc 10 38,show 10+38=48 from rfl] at h
  omega

theorem first_time {w : Nat} (hw : 0 < w) (g : Nat) (mem : Mem) (v : Nat) :
    (first g w mem v).time ≤ selectTime g w := by
  have h := Search.boundary_time (passed_time hw (2^g) mem false v) (g+2) 0
  unfold selectTime first
  dsimp only
  rw [← Nat.add_assoc 10 38,show 10+38=48 from rfl] at h
  omega

end RangeMode.Unary
