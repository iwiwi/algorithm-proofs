module

public import Interval.FastPop

@[expose] public section

/-!
The immutable epoch base has rank d+1. Every edit carries through
equal ranks. A deletion first updates the existing versions.
-/
namespace Interval.Fast

def Layout (d r : Nat) : Frames → Prop
  | [] => True
  | b :: bs => r ≤ b.rank ∧ b.rank ≤ d+1 ∧ b.bag.items.length ≤ 2^b.rank ∧
      Layout d (b.rank + 1) bs

def weight : Frames → Nat
  | [] => 0
  | b :: bs => 2^b.rank + weight bs

def reserve (d r : Nat) : Nat := (d+1-r) * (factor d + 2)

def fund (d : Nat) : Frames → Nat
  | [] => 0
  | b :: bs => reserve d b.rank * b.bag.items.length + fund d bs

variable {d r c : Nat} {p xs : Pool} {s t : Frames}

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

theorem rank_le (space : 2^r + weight s < 2^(d+2)) : r ≤ d+1 := by
  by_cases h : d+2 ≤ r
  · have := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  · omega

theorem reserve_step (small : r ≤ d) : reserve d r = reserve d (r+1) + factor d + 2 := by
  unfold reserve
  rw [show d+1-r = (d+1-(r+1)) + 1 by omega, Nat.succ_mul]
  omega

def carry (d r : Nat) (xs : Pool) : Frames → Update
  | [] => push d r xs []
  | b :: bs =>
    if b.rank = r then
      let ys := b.bag.items
      let u := carry d (r+1) (xs ++ ys) bs
      ⟨u.frames, 1 + xs.length + ys.length + u.work⟩
    else push d r xs (b :: bs)

def Carried (d r : Nat) (xs p : Pool) (s : Frames) (c : Nat) (u : Update) : Prop :=
  Layout d r u.frames ∧ weight u.frames = 2^r + weight s ∧
  ∃ q c', Chain d 0 u.frames q c' ∧ q.Perm (xs ++ p) ∧
    u.work + c' + fund d u.frames ≤
      c + fund d s + (reserve d r + factor d) * xs.length + 2 * (s.length+1) ∧
    u.work + c' ≤ c + 2 + factor d * (xs ++ p).length + s.length * (1 + (xs ++ p).length)

theorem push_base (chain : Chain d (2^r) s p c) (lay : Layout d (r+1) s)
    (fit : FitsWord d (xs ++ p)) (size : xs.length ≤ 2^r)
    (room : 2^r + weight s < 2^(d+2)) :
    Carried d r xs p s c (push d r xs s) := by
  obtain ⟨q, c', ch, perm, len, bill⟩ := push_ok r chain fit
  refine ⟨⟨Nat.le_refl _, rank_le room, by rw [← len] at size; exact size, lay⟩,
    rfl, q, c', ch, perm, ?_, ?_⟩
  · simp only [push, fund, len, Nat.add_mul] at bill ⊢
    omega
  · rw [List.length_append, Nat.mul_add]
    omega

theorem carry_ok (chain : Chain d (2^r) s p c) (lay : Layout d r s)
    (fit : FitsWord d (xs ++ p)) (size : xs.length ≤ 2^r)
    (room : 2^r + weight s < 2^(d+2)) :
    Carried d r xs p s c (carry d r xs s) := by
  induction s generalizing p xs r c with
  | nil =>
    rw [carry]
    exact push_base chain True.intro fit size room
  | cons b bs ih =>
    obtain ⟨minR, maxR, cap, tailLayout⟩ := lay
    rw [carry]
    split
    next eq =>
      obtain ⟨_, _, f, A, cl, cb, base, perm, layer, _, ec⟩ := chain
      have step : (b.bag.items ++ baseOf f p).Perm p :=
        (perm.append_right _).trans (List.filter_append_perm f p)
      have pm : ((xs ++ b.bag.items) ++ baseOf f p).Perm (xs ++ p) := by
        rw [List.append_assoc]
        exact step.append_left _
      have fit' := fit.perm pm.symm
      have tw : 2^(r+1) + weight bs = 2^r + weight (b :: bs) := by
        rw [weight, eq, Nat.pow_succ]; omega
      have room' : 2^(r+1) + weight bs < 2^(d+2) := by rw [tw]; exact room
      have rank : r ≤ d := by have := rank_le room'; omega
      rw [eq] at cap tailLayout
      have size' : (xs ++ b.bag.items).length ≤ 2^(r+1) := by
        rw [List.length_append, Nat.pow_succ]; omega
      rw [eq, ← Nat.mul_two, ← Nat.pow_succ] at base
      obtain ⟨lay', wt', q, c', ch', pm', pay, live⟩ := ih base tailLayout fit' size' room'
      simp only [Nat.succ_eq_add_one] at pay live
      have lo : Layout d r (carry d (r+1) (xs ++ b.bag.items) bs).frames := by
        generalize (carry d (r+1) (xs ++ b.bag.items) bs).frames = fs at lay' ⊢
        cases fs with
        | nil => trivial
        | cons fr rest => exact ⟨by have := lay'.1; omega, lay'.2⟩
      refine ⟨lo, wt'.trans tw, q, c', ch', pm'.trans pm, ?_, ?_⟩
      · rw [List.length_append, Nat.mul_add] at pay
        simp only [fund, eq, reserve_step rank, List.length_cons]
        simp only [Nat.add_mul] at pay ⊢
        omega
      · rw [pm.length_eq] at live
        have cap : b.bag.items.length ≤ p.length := by
          have len := step.length_eq
          rw [List.length_append] at len
          omega
        rw [List.length_cons, Nat.succ_mul]
        have size := List.length_append (as := xs) (bs := p)
        dsimp only
        omega
    next neq =>
      exact push_base chain ⟨by omega, maxR, cap, tailLayout⟩ fit size room

end Interval.Fast
