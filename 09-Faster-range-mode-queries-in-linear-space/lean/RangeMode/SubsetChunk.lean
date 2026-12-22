module

public import RangeMode.SubsetPattern

@[expose] public section

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

namespace Shape

def many (p : Shape) (S : Mask) (g : Nat) := weight p.n (p.part S g) / p.a + 1
def start (p : Shape) (S : Mask) (g : Nat) := total g (p.many S)
def group (p : Shape) (S : Mask) (r : Nat) :=
  threshold p.b (fun g => p.start S (g+1)) (r+1)
def offset (p : Shape) (S : Mask) (r : Nat) := r-p.start S (p.group S r)
def desc (p : Shape) (S : Mask) (r : Nat) :=
  let g := p.group S r
  pair p.patterns g (p.pattern S g (p.offset S r))

def Fits (p : Shape) (S : Mask) := weight p.U S + p.b*p.a ≤ p.A*p.a

theorem many_le (p : Shape) (S : Mask) (g : Nat) : p.many S g ≤ p.n+1 :=
  Nat.succ_le_succ (Nat.le_trans (Nat.div_le_self _ _) (weight_bound _ _))

theorem next (p : Shape) (S : Mask) (g : Nat) :
    p.start S (g+1) = p.start S g+p.many S g := rfl

theorem mono (p : Shape) (S : Mask) (g h : Nat) (he : g ≤ h) : p.start S g ≤ p.start S h := by
  induction h with
  | zero => simp [show g=0 by omega]
  | succ h ih =>
    by_cases hh : g=h+1
    · simp [hh]
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem Fits.space {p : Shape} {S : Mask} (h : p.Fits S) : p.start S p.b ≤ p.A := by
  apply Nat.le_of_mul_le_mul_right _ p.ha
  apply Nat.le_trans _ h
  rw [start,← Corner.sum_times,U,weight,Corner.grid_total,← total_const p.b p.a,← total_add]
  apply total_le; intro g _
  rw [many,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem group_le (p : Shape) (S : Mask) (r : Nat) : p.group S r ≤ p.b :=
  threshold_le _ _ _

theorem group_test {p : Shape} {g : Nat} (hg : g < p.b) (S : Mask) (r : Nat) :
    p.group S r ≤ g ↔ r < p.start S (g+1) :=
  threshold_spec (fun _ _ h => p.mono S _ _ (Nat.succ_le_succ h)) hg _

theorem group_floor (p : Shape) (S : Mask) (r : Nat) : p.start S (p.group S r) ≤ r := by
  have hh := p.group_le S r
  generalize he : p.group S r = g at *
  cases g with
  | zero => exact Nat.zero_le _
  | succ g =>
    have hv := group_test (show g < p.b by omega) S r
    omega

theorem group_ceiling {p : Shape} {S : Mask} {r : Nat} (h : p.group S r < p.b) :
    r < p.start S (p.group S r + 1) := (group_test h _ _).mp (Nat.le_refl _)

theorem at_group {p : Shape} {g : Nat} {S : Mask} {r : Nat} (hg : g < p.b)
    (hl : p.start S g ≤ r) (hh : r < p.start S (g+1)) : p.group S r = g := by
  have hu := (group_test hg _ _).mpr hh
  by_cases he : p.group S r < g
  · have ha := group_ceiling (Nat.lt_trans he hg)
    exact False.elim (Nat.not_le_of_gt ha (Nat.le_trans (p.mono S _ _ he) hl))
  · omega

theorem desc_lt (p : Shape) (S : Mask) (r : Nat) : p.desc S r < p.C :=
  pair_lt (Nat.lt_succ_of_le (p.group_le S r)) (p.pattern_lt ..)

end Shape

end RangeMode.Subset
