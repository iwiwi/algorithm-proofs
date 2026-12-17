module

public import Sorting.Dense

@[expose] public section

/-!
# A greedy sequence of short and long slots
-/

namespace Sorting.Lines
noncomputable section
open Finset
open scoped Classical

variable {α : Type}

def Near (g : ℝ) (s : Finset α) (f : α → ℝ) (a : ℝ) :=
  ∃ x ∈ s, |f x-a| ≤ 8/g

def cursor (g d w : ℝ) (s : Finset α) (f : α → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => let z := cursor g d w s f n
           z + if Near g s f (z+w/2) then w else d

structure Walk (g d w : ℝ) (s : Finset α) (f : α → ℝ) (z : ℕ → ℝ) : Prop where
  lo : 1/3 ≤ d
  hi : w ≤ 1/2
  inc : d ≤ w
  start : z 0 = 0
  step : ∀ n, z (n+1) = z n + if Near g s f (z n+w/2) then w else d

def longs (s : Finset α) (f : α → ℝ) (g w : ℝ) (z : ℕ → ℝ) (n : ℕ) :=
  (range n).filter fun k => Near g s f (z k + w/2)

variable {g d w x a : ℝ} {s : Finset α} {f : α → ℝ} {z : ℕ → ℝ}

theorem cursor_walk (hl : 1/3 ≤ d) (hh : w ≤ 1/2) (he : d ≤ w)
    (g : ℝ) (s : Finset α) (f : α → ℝ) : Walk g d w s f (cursor g d w s f) :=
  ⟨hl,hh,he,rfl,fun _ => by rw [cursor]⟩

namespace Walk

variable (h : Walk g d w s f z)
include h

theorem width (i : ℕ) :
    z (i+1) - z i = d ∨ (z (i+1) - z i = w ∧ Near g s f (z i+w/2)) := by
  rw [h.step,add_sub_cancel_left]
  split
  · exact Or.inr ⟨rfl,by assumption⟩
  · exact Or.inl rfl

theorem bounds (i : ℕ) : 1/3 ≤ z (i+1) - z i ∧ z (i+1) - z i ≤ 1/2 := by
  rcases h.width i with he|he
  · rw [he];exact ⟨h.lo,h.inc.trans h.hi⟩
  · rw [he.1];exact ⟨h.lo.trans h.inc,h.hi⟩

theorem strict : StrictMono z :=
  strictMono_nat_of_lt_succ fun i => sub_pos.mp (lt_of_lt_of_le (by norm_num) (h.bounds i).1)

theorem loc (i : ℕ) : (i:ℝ)/3 ≤ z i ∧ z i ≤ (i:ℝ)/2 := by
  induction i with
  | zero => simp [h.start]
  | succ i ih =>
    rw [Nat.cast_succ]
    constructor <;> linarith only [ih.1,ih.2,(h.bounds i).1,(h.bounds i).2]

theorem distance (n : ℕ) : z n = n*d + ((longs s f g w z n).card:ℝ)*(w-d) := by
  induction n with
  | zero => simp [longs,h.start]
  | succ n ih =>
    rw [h.step]
    unfold longs at *
    rw [card_filter,sum_range_succ,Nat.cast_succ,Nat.cast_add]
    rw [card_filter] at ih
    split <;> simp only [Nat.cast_zero,Nat.cast_one] <;> linarith only [ih]

theorem first (ha : 0 ≤ a) : ∃ m, a ≤ z m ∧ z m ≤ a+1 := by
  obtain ⟨n,hn⟩ := exists_nat_ge (3*a)
  have he : ∃ m, a ≤ z m := ⟨n,by linarith only [hn,(h.loc n).1]⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  generalize hh : Nat.find he = k
  rcases k with _|k
  · rw [h.start];linarith only [ha]
  · have hv := lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega))
    linarith only [hv,(h.bounds k).2]

/-- Up to the first long slot, the walk is an exact progression. -/
theorem progress (m j : ℕ) :
    z (m+j) = z m + j*d ∨
      ∃ l, Near g s f (z l+w/2) ∧ z m ≤ z l ∧ z l ≤ z m + j*d := by
  induction j with
  | zero => left;simp
  | succ j ih =>
    rw [Nat.add_succ,h.step,Nat.cast_succ]
    rcases ih with he|⟨l,hl,hv,hu⟩
    · split
      next ht =>
        right
        exact ⟨_,ht,h.strict.monotone (Nat.le_add_right m j),by linarith only [he,h.lo]⟩
      next => left;linarith only [he]
    · right;exact ⟨l,hl,hv,by linarith only [hu,h.lo]⟩

theorem intercept (m j : ℕ) (hp : Near g s f (z m + j*d + w/2)) :
    ∃ l, Near g s f (z l+w/2) ∧ z m ≤ z l ∧ z l ≤ z m + j*d := by
  rcases h.progress m j with he|he
  · exact ⟨_,he.symm ▸ hp,h.strict.monotone (Nat.le_add_right m j),he.le⟩
  · exact he

end Walk
end
end Sorting.Lines
