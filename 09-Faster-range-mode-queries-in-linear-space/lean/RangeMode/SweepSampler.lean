module

public import RangeMode.SweepGain

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Test

def fine (p : Test) (a : Nat) := decide ((a+4)*p.m ≤ 4*p.T)
def debit (p : Test) (a : Nat) := if p.fine a then 0 else p.e

theorem gain_step {a m y W l : Nat} (h : (a+4)*m ≤ 4*W)
    (hl : m^2 ≤ 4*W*l) (hg : y+l ≤ m) : (a+5)*y ≤ 4*W := by
  by_cases hh : (a+5)*m ≤ 4*W
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hh
  have hp : 0 < W := by
    by_cases he : W = 0
    · rw [he,Nat.mul_zero,Nat.add_mul] at h
      have : m = 0 := by omega
      rw [this,Nat.mul_zero] at hh; omega
    · omega
  have hv : m ≤ (a+5)*l := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*W from Nat.mul_pos (by decide) hp)
    have h1 := Nat.mul_le_mul_right m (Nat.le_of_not_ge hh)
    have h2 := Nat.mul_le_mul_left (a+5) hl
    rw [Nat.mul_assoc (a+5),← Nat.pow_two] at h1
    rw [Nat.mul_left_comm] at h2
    exact Nat.le_trans h1 h2
  have hu := Nat.mul_le_mul_left (a+5) hg
  rw [Nat.mul_add,Nat.add_mul a 5 m] at hu
  rw [Nat.add_mul] at h
  omega

theorem next {p : Test} {a b : Nat} (h : p.fine a = true) (hn : p.nice b = true) :
    { p with live := p.afterKey b }.fine (a+1) = true := by
  apply decide_eq_true
  have ht := of_decide_eq_true (Bool.and_eq_true_iff.mp hn).2
  exact gain_step (of_decide_eq_true h) ht (p.gain_ok b)

end Test

/-- A single phase, with s rows of P common samples in its library.
The mask E can depend on the input and on all previous phases. -/
structure Pool where
  G : Nat
  d : Nat
  P : Nat
  gp : 0 < G
  E : MatrixB
  v : Nat → Val

namespace Pool

abbrev State := Nat → MatrixB

def test (p : Pool) (x : State) (g : Nat) : Test := ⟨p.G,p.d,p.E g,x g,p.v g⟩
def graph (p : Pool) (x : State) : Ref.Graph :=
  ⟨p.G,1,p.gp,fun g b _ => (p.test x g).nice b⟩

def skip (p : Pool) (x : State) (g : Nat) := (p.graph x).free p.P g 0
def choose (p : Pool) (x : State) (g : Nat) :=
  if p.skip x g then p.P else (p.graph x).choice p.P g 0

def update (p : Pool) (x : State) : State := fun g =>
  if p.skip x g then x g
  else (p.test x g).afterKey ((p.graph x).ref (p.choose x g))

def step (p : Pool) : Nat → State
  | 0 => fun _ _ _ => true
  | a+1 => p.update (p.step a)

def picked (p : Pool) (g a : Nat) := p.choose (p.step a) g
def ref (p : Pool) (a : Nat) := (p.graph (p.step a)).ref

theorem ref_lt (p : Pool) (a b : Nat) : p.ref a b < p.G :=
  ((p.graph (p.step a)).ref_ok b).1

theorem slot_lt (p : Pool) (g a : Nat) : p.picked g a ≤ p.P := by
  unfold picked choose
  split
  · exact Nat.le_refl _
  · rename_i h; exact Nat.le_of_lt (Ref.Graph.assignment (Bool.eq_false_iff.mpr h)).1

theorem chosen {p : Pool} {g a : Nat} (h : p.picked g a < p.P) :
    p.E g (p.ref a (p.picked g a)) = true := by
  have hb : p.skip (p.step a) g = false := by
    by_cases he : p.skip (p.step a) g = true
    · simp [picked,choose,he] at h
    · exact Bool.eq_false_iff.mpr he
  have hn := (Ref.Graph.assignment hb).2
  rw [picked,choose,ite_eq_right (by simp [hb])]
  exact (Bool.and_eq_true_iff.mp hn).1

theorem keep_iff (p : Pool) (g s h k : Nat) : p.step s g h k = true ↔
    ∀ a < s, p.picked g a < p.P → p.v g (p.ref a (p.picked g a)) k < p.v g h k := by
  induction s with
  | zero => simp [step]
  | succ s ih =>
    rw [step,update]
    cases he : p.skip (p.step s) g with
    | true =>
      rw [ite_eq_left rfl,ih]
      constructor
      · intro hh a ha hl
        by_cases hq : a = s
        · simp [picked,choose,hq,he] at hl
        exact hh a (by omega) hl
      · exact fun hh a ha => hh a (by omega)
    | false =>
      have hl : p.picked g s < p.P := by
        rw [picked,choose,ite_eq_right (by simp [he])]
        exact (Ref.Graph.assignment he).1
      rw [ite_eq_right (by decide : (false = true) → False)]
      change (p.step s g h k && decide (p.v g (p.ref s (p.picked g s)) k < p.v g h k)) = true ↔ _
      rw [Bool.and_eq_true_iff,decide_eq_true_eq,ih]
      constructor
      · rintro ⟨hh,hx⟩ a ha hu
        by_cases hq : a = s
        · rwa [hq]
        exact hh a (by omega) hu
      · exact fun hh => ⟨fun a ha => hh a (by omega),hh s (by omega) hl⟩

end Pool

end RangeMode.Sweep
