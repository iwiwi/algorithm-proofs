module

public import Sorting.Live.Count

@[expose] public section

/-!
# Updating a slot after an insertion
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

variable {b : ℝ} {s : q.Slot} {l d : ℕ}

def left (b a : ℝ) := if b < a then a+1 else a

theorem left_expand {c : ℝ} (b : ℝ) (h : a ≤ c) :
    c-a ≤ left b c-left b a := by
  unfold left
  split <;> split <;> linarith

def disturb (q : Board) (b : ℝ) (j : q.Level) (a e : ℝ) :=
  if q.W j ≤ e ∨ (a ≤ b ∧ b ≤ a+2*q.D j) then (1:ℝ) else 0

def move (b : ℝ) : q.Slot → q.Slot
  | .wait j a e => .wait j (left b a) (e + q.disturb b j a e)
  | .ready k => .ready k

@[simp] theorem move_done (s : q.Slot) : (move b s).done = s.done := by
  cases s <;> rfl

theorem dist_low : 0 ≤ q.disturb b j a e := by unfold disturb;split <;> norm_num
theorem dist_high : q.disturb b j a e ≤ 1 := by unfold disturb;split <;> norm_num

theorem was_live (h : (move b s).level = some j) :
    s.level = some j ∧ (move b s).look = left b s.look := by
  cases s with
  | ready => contradiction
  | wait i a e =>
    simp only [move,Slot.level] at h
    split at h
    next hd =>
      cases h
      exact ⟨Slot.wait_level.mpr
        ((le_add_of_nonneg_right dist_low).trans_lt hd),rfl⟩
    next => contradiction

theorem fee_move (b : ℝ) (s : q.Slot) :
    q.fee (move b s) ≤ q.fee s + toll b s := by
  have ht := toll_nn (a := b) (s := s)
  cases s with
  | ready => exact le_add_of_nonneg_right ht
  | wait i a e =>
    rw [move,fee,fee]
    rcases le_or_gt (q.W i) e with h|h
    · have he := mul_le_mul_of_nonneg_left h (q.rp i).le
      rw [q.rw' i] at he
      unfold extra
      rw [min_eq_left he]
      exact (add_le_add_right (min_le_left _ _) _).trans (le_add_of_nonneg_right ht)
    have he : q.rate i * e ≤ q.t :=
      (mul_le_mul_of_nonneg_left h.le (q.rp i).le).trans_eq (q.rw' i)
    unfold extra
    rw [min_eq_right he]
    apply le_trans (add_le_add_right (min_le_right _ _) _)
    rw [mul_add,← add_assoc]
    apply add_le_add le_rfl
    unfold disturb
    split
    next hh =>
      rw [mul_one]
      exact toll_pays (j := i) ⟨Slot.wait_level.mpr h,hh.resolve_left h.not_ge⟩
    next => simpa using ht

theorem exact_gap (r : Finset (Fin n)) (y : Fin n) (ρ : Rank n) :
    gap (insert y r) y ρ = gap r y ρ := by simp [gap,filter_insert]

theorem locate (hs : Known Q (insert y r)) (hQ : ∃ ρ, Q ρ) :
    ∃ b : ℝ, ∀ ρ, Q ρ → (gap r y ρ:ℝ) = b := by
  obtain ⟨ρ,hρ⟩ := hQ
  refine ⟨gap r y ρ,fun ρ' hρ' => ?_⟩
  have he := hs.gap_eq hρ' hρ (mem_insert_self y r)
  rw [exact_gap,exact_gap] at he
  exact_mod_cast he


theorem shift_gap (ρ : Rank n) (hy : y ∉ r)
    (hb : (gap r y ρ:ℝ) = b) (ha : a ≤ (gap r x ρ:ℝ))
    (he : (gap r x ρ:ℝ) < a + q.D j + e) :
    left b a ≤ (gap (insert y r) x ρ:ℝ) ∧
      (gap (insert y r) x ρ:ℝ) < left b a + q.D j + (e + q.disturb b j a e) := by
  have hu : (gap (insert y r) x ρ:ℝ) ≤ (gap r x ρ:ℝ)+1 := by
    exact_mod_cast (gap_insert r x y ρ).2
  have hl : (gap r x ρ:ℝ) ≤ (gap (insert y r) x ρ:ℝ) :=
    Nat.cast_le.mpr (gap_insert r x y ρ).1
  unfold left
  split
  next h =>
    have hr : ρ y < ρ x := by
      by_contra! hc
      have hu' := Nat.cast_le (α := ℝ) |>.mpr (gap_mono r hc)
      linarith only [hb,hu',h,ha]
    have hd : gap (insert y r) x ρ = gap r x ρ+1 := by
      unfold gap
      rw [filter_insert,ite_eq_left hr,card_insert_of_notMem (by simp [hy])]
    have hd' : (gap (insert y r) x ρ:ℝ) = (gap r x ρ:ℝ)+1 := by exact_mod_cast hd
    constructor <;> linarith only [hd',ha,he,dist_low (q := q) (b := b) (j := j) (a := a) (e := e)]
  next h =>
    refine ⟨ha.trans hl,?_⟩
    unfold disturb
    split
    next => linarith only [hu,he]
    next h' =>
      have hc := lt_of_not_ge (show ¬q.W j ≤ e from fun h₀ => h' (.inl h₀))
      have hd := lt_of_not_ge (show ¬b ≤ a+2*q.D j from fun h₀ =>
        h' (.inr ⟨le_of_not_gt h,h₀⟩))
      have hr : ¬ ρ y < ρ x := by
        intro hρ
        have hg := Nat.cast_le (α := ℝ) |>.mpr (gap_mono r hρ.le)
        linarith only [hg,he,hb,hc,hd,q.wd j]
      have heq : gap (insert y r) x ρ = gap r x ρ := by simp [gap,filter_insert,hr]
      simpa only [heq,add_zero] using he

theorem move_cert (h : q.Cert P r (l+1) (d+1) x s)
    (hy : y ∉ r) (hQ : ∀ ρ, Q ρ → P ρ) (hb : ∀ ρ, Q ρ → (gap r y ρ:ℝ) = b) :
    q.Cert Q (insert y r) l d x (move b s) := by
  cases s with
  | ready k => exact (Window.insert h y).weaken hQ
  | wait j a e =>
    obtain ⟨ha,he,h₁,h₂⟩ := h
    rw [Nat.cast_add,Nat.cast_one] at h₁
    refine ⟨?_,add_nonneg he dist_low,?_,fun ρ hρ =>
      shift_gap ρ hy (hb ρ hρ) (h₂ ρ (hQ ρ hρ)).1 (h₂ ρ (hQ ρ hρ)).2⟩
    · unfold left;split <;> linarith only [ha]
    · linarith only [h₁,dist_high (q := q) (b := b) (j := j) (a := a) (e := e)]


end
end Sorting.Live.Board
