module

public import Interval.DirectChain

@[expose] public section

namespace Interval.Direct

open OrderedKeys (Tree Token)
variable {τ : Domain}

/-- Removing a job preserves all batch ranks and never increases any live
batch size. -/
inductive Shrunk : Frames τ → Frames τ → Prop where
  | nil : Shrunk [] []
  | cons {b a : Frame τ} {s t : Frames τ} :
    a.rank = b.rank → a.items.length ≤ b.items.length →
    Shrunk s t → Shrunk (b :: s) (a :: t)

theorem Shrunk.refl (s : Frames τ) : Shrunk s s := by
  induction s with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl (Nat.le_refl _) ih

theorem Shrunk.length {s t : Frames τ} (h : Shrunk s t) : t.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

def Layout (d r : Nat) : Frames τ → Prop
  | [] => True
  | b :: bs => r ≤ b.rank ∧ b.rank ≤ d+1 ∧ b.items.length ≤ 2^b.rank ∧
      Layout d (b.rank + 1) bs

def weight : Frames τ → Nat
  | [] => 0
  | b :: bs => 2^b.rank + weight bs

def reserve (d r : Nat) : Nat := (d+1-r) * (2*factor d + 2)

def fund (d : Nat) : Frames τ → Nat
  | [] => 0
  | b :: bs => reserve d b.rank * b.items.length + fund d bs

variable {d r c : Nat} {p : Pool τ.T} {s t : Frames τ}

theorem Layout.length (l : Layout d r s) : s.length ≤ d+2-r := by
  induction s generalizing r with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨_, _, _, tail⟩ := l
    have := ih tail
    rw [List.length_cons]
    omega

theorem Shrunk.save (le : Shrunk s t) (l : Layout d r s) :
    Layout d r t ∧ weight t = weight s ∧ fund d t ≤ fund d s := by
  induction le generalizing r with
  | nil => exact ⟨True.intro, rfl, Nat.le_refl _⟩
  | @cons b a s t eq len down ih =>
    obtain ⟨minRank, cap, bound, tail⟩ := l
    obtain ⟨l', we, cost⟩ := ih tail
    simp only [Layout, weight, fund, eq, we]
    exact ⟨⟨minRank, cap, Nat.le_trans len bound, l'⟩, True.intro,
      Nat.add_le_add (Nat.mul_le_mul_left _ len) cost⟩

theorem reserve_step (small : r ≤ d) : reserve d r = reserve d (r+1) + 2*factor d + 2 := by
  unfold reserve
  rw [show d+1-r = (d+1-(r+1)) + 1 by omega, Nat.succ_mul]
  omega

def lag (a : Nat) : Frames τ → Nat
  | [] => 0
  | b :: bs => a + lag (a + 2^b.rank) bs

variable {a : Nat} {X : Times τ} {u : Tree τ}

theorem Layout.lag_sum (l : Layout d r s) (rr : r ≤ d+1) (young : a ≤ 2^r) :
    weight s + 2^r ≤ 2^(d+1) ∨
      (lag a s + 2*2^(d+1) ≤ a + 2*weight s ∧
       s.length + 2^(d+1) ≤ weight s + 1) := by
  induction s generalizing r a with
  | nil =>
    left
    simp only [weight, Nat.zero_add]
    exact Nat.pow_le_pow_right (by decide) rr
  | cons b bs ih =>
    obtain ⟨lo, hi, _, down⟩ := l
    have pos : 0 < 2^b.rank := Nat.pow_pos (by decide)
    have widths := Nat.pow_le_pow_right (n := 2) (by decide) lo
    by_cases high : b.rank = d+1
    · have last : bs = [] := by
        cases bs with
        | nil => rfl
        | cons x xs =>
          obtain ⟨gt, bound, _⟩ := down
          omega
      subst bs
      right
      simp [weight, lag, high, Nat.add_comm]
    have next : a + 2^b.rank ≤ 2^(b.rank+1) := by rw [Nat.pow_succ]; omega
    have h := ih down (by omega) next
    rw [Nat.pow_succ 2 b.rank] at h
    simp only [weight, lag, List.length_cons]
    omega

theorem Layout.age (l : Layout d 0 s) (wt : weight s = 2^(d+1)+a) :
    lag 0 s ≤ 2*a ∧ s.length ≤ a+1 := by
  have h := l.lag_sum (Nat.zero_le _) (Nat.zero_le _)
  simp only [Nat.pow_zero] at h
  omega

theorem Chain.cap (h : Chain X u a s p c) (short : u.height ≤ height d) :
    c ≤ factor d * (p.length + 2*lag a s) := by
  induction s generalizing a p c with
  | nil => rw [h.2.2]; exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨_,f,A,cl,cb,prev,layer,space,eq⟩ := h
    have tail := ih prev
    have fee : 8*(u.height+1) ≤ factor d := by unfold factor height at *; omega
    have here := Nat.le_trans layer.bound (Nat.mul_le_mul fee space)
    have sum := split_length X f p
    rw [lag,← sum]
    rw [Nat.mul_add 2]
    simp only [Nat.mul_add] at here tail ⊢
    omega

end Interval.Direct
