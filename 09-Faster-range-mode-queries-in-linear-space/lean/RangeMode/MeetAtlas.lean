module

public import RangeMode.MeetArea

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

structure Atlas where
  r : Nat
  large : 8 ≤ r

namespace Atlas

def t (a : Atlas) := 2^a.r
def Z (a : Atlas) := 2^a.t
def b (a : Atlas) := 3*a.t
def seeds (a : Atlas) := a.Z^6
def e (a : Atlas) (m : Nat) := max a.r (m.log2+1-a.r)
def index (a : Atlas) (u : Nat) : Shape :=
  ⟨a.r,min (5*a.r) (max a.r u),a.large,by omega,by omega⟩
def shape (a : Atlas) (l r : Items) := a.index (max (a.e l.n) (a.e r.n))
def small (a : Atlas) (l : Items) := l.n ≤ a.t^5 ∧ ∀ k < l.n, l.token k < 2^a.b

theorem zp (a : Atlas) : 0 < a.Z := (a.index 0).zp
theorem tp (a : Atlas) : 0 < a.t := (a.index 0).tp
theorem sp (a : Atlas) : 0 < a.seeds := Nat.pow_pos a.zp
theorem reg (a : Atlas) (u : Nat) : (a.index u).seeds = a.seeds := (a.index u).seeds_eq

theorem e_le {a : Atlas} {l : Items} (h : a.small l) : a.e l.n ≤ 5*a.r := by
  have hh := h.1
  rw [t,← Nat.pow_mul] at hh
  have hl : l.n.log2 ≤ a.r*5 := by
    by_cases hz : l.n=0
    · simp [hz]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_trans (Nat.log2_self_le hz) hh)
  have := a.large; unfold e; omega

theorem exact_e {a : Atlas} {l r : Items} (hl : a.small l) (hr : a.small r) :
    (a.shape l r).e=max (a.e l.n) (a.e r.n) := by
  have := e_le hl; have := e_le hr
  unfold shape index; dsimp
  unfold e at *; omega

theorem left {a : Atlas} {l r : Items} (hl : a.small l) (hr : a.small r) :
    l.fits (a.shape l r) := by
  refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_log2_self ?_),hl.2⟩
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [Shape.bits,exact_e hl hr]
  change _ ≤ _+a.r
  unfold e; omega

theorem right {a : Atlas} {l r : Items} (hl : a.small l) (hr : a.small r) :
    r.fits (a.shape l r) := by
  rw [shape,Nat.max_comm]
  exact left hr hl

theorem single (a : Atlas) (n : Nat) :
    2^(a.e n+a.r) ≤ a.t*a.t + 2*n := by
  by_cases hh : n.log2+1-a.r ≤ a.r
  · rw [e,Nat.max_eq_left hh,t,Nat.pow_add]; exact Nat.le_add_right ..
  have hn : n ≠ 0 := by intro h; subst n; simp at hh; have := a.large; omega
  rw [e,Nat.max_eq_right (by omega),Nat.sub_add_cancel (by omega),Nat.pow_succ']
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.log2_self_le hn)) (Nat.le_add_left ..)

theorem capacity {a : Atlas} {l r : Items} (hl : a.small l) (hr : a.small r) :
    (a.shape l r).m ≤ a.t*a.t + 2*l.n + 2*r.n := by
  rw [Shape.m,Shape.bits,exact_e hl hr]
  change 2^(_+a.r) ≤ _
  have := a.single l.n; have := a.single r.n
  cases Nat.le_total (a.e l.n) (a.e r.n) with
  | inl h => rw [Nat.max_eq_right h]; omega
  | inr h => rw [Nat.max_eq_left h]; omega

end Atlas

end RangeMode.Meet
