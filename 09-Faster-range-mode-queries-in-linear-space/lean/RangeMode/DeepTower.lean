module

public import RangeMode.DeepChain

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- Starting at four changes the usual iterated logarithm by a constant.
At run time all powers in a threshold test can be saturated at t. -/
def tower : Nat → Nat
  | 0 => 4
  | n+1 => 2^(tower n)

theorem increase (n : Nat) : tower n < tower (n+1) := by
  rw [tower]; exact Nat.lt_two_pow_self

theorem tower_mono {m n : Nat} (h : m ≤ n) : tower m ≤ tower n := by
  induction n with
  | zero => simp [show m = 0 by omega]
  | succ n ih =>
    by_cases he : m = n+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (increase n))

theorem above (n : Nat) : n+4 ≤ tower n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := increase n; omega

def reach (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if t ≤ tower n then reach t n else n+1

def height (t : Nat) := reach t t

theorem reach_spec {t n : Nat} (h : t ≤ tower n) :
    t ≤ tower (reach t n) ∧ ∀ m, t ≤ tower m → reach t n ≤ m := by
  induction n with
  | zero => exact ⟨h,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [reach]; split
    · exact ih (by assumption)
    · rename_i hn
      refine ⟨h,fun m hm => ?_⟩
      by_cases hl : m ≤ n
      · exact False.elim (hn (Nat.le_trans hm (tower_mono hl)))
      · omega

theorem height_ok (t : Nat) : t ≤ tower (height t) ∧ ∀ m, t ≤ tower m → height t ≤ m :=
  reach_spec (by have := above t; omega)

theorem height_mono {t u : Nat} (h : t ≤ u) : height t ≤ height u :=
  (height_ok t).2 _ (Nat.le_trans h (height_ok u).1)

theorem height_log (t : Nat) : height t ≤ t.log2+1 := by
  apply (height_ok t).2
  rw [tower]
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by have := above t.log2; omega))

def passWidth (t n : Nat) := min t (2*tower n)
def rounds (t : Nat) : Nat → List Nat
  | 0 => [passWidth t 0]
  | n+1 => passWidth t (n+1)::rounds t n

def stages (t : Nat) := rounds t (height t)

theorem head_rounds (t n : Nat) : Sim.head (rounds t n) = passWidth t n := by
  cases n <;> rfl

theorem length_rounds (t n : Nat) : (rounds t n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds,List.length_cons,ih]

theorem stages_len (t : Nat) : (stages t).length = height t+1 := length_rounds _ _

theorem stages_head (t : Nat) : Sim.head (stages t) = t := by
  rw [stages,head_rounds,passWidth]
  exact Nat.min_eq_left (by have := (height_ok t).1; omega)

theorem jumps (t n : Nat) :
    6*(passWidth t (n+1)*passWidth t (n+1)) ≤ 1024*2^(passWidth t n) := by
  unfold passWidth
  by_cases ht : t ≤ 2*tower n
  · rw [Nat.min_eq_left ht]
    apply Nat.le_trans (Nat.mul_le_mul_left 6 (Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.min_le_left _ _)))
    have hh := Linear.power_absorb t (by decide : 0 < 2)
    rw [Nat.pow_two] at hh
    omega
  rw [Nat.min_eq_right (by omega : 2*tower n ≤ t)]
  have e : 2*tower (n+1)*(2*tower (n+1)) = 4*2^(2*tower n) := by
    rw [Nat.mul_mul_mul_comm,tower,← Nat.pow_add,Nat.two_mul (tower n)]
  apply Nat.le_trans (Nat.mul_le_mul_left 6 (Nat.mul_le_mul (Nat.min_le_right _ _) (Nat.min_le_right _ _)))
  rw [e]; omega

theorem power_width (t n r : Nat) (he : t = 2^r) :
    ∃ v, v ≤ r ∧ passWidth t n = 2^v := by
  have hx : ∃ u, 2*tower n = 2^u := by
    cases n with
    | zero => exact ⟨3,rfl⟩
    | succ n => exact ⟨tower n+1,by rw [tower,Nat.pow_succ']⟩
  obtain ⟨u,hu⟩ := hx
  rw [passWidth,hu,he]
  by_cases h : u ≤ r
  · exact ⟨u,h,Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h)⟩
  · exact ⟨r,Nat.le_refl _,Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem pass_good {p : Sim} {r : Nat} (he : p.t = 2^r) (n : Nat) :
    p.Width (passWidth p.t n) := by
  obtain ⟨v,hv,he'⟩ := power_width _ n _ he
  have hd : passWidth p.t n ∣ p.t := by
    refine ⟨2^(r-v),?_⟩
    rw [he',he,← Nat.pow_add,Nat.add_sub_of_le hv]
  exact ⟨by rw [he']; exact Nat.pow_pos (by decide),Nat.min_le_left _ _,Nat.mul_div_cancel' hd⟩

theorem stages_safe {p : Sim} {r : Nat} (he : p.t = 2^r) : p.safe (stages p.t) := by
  suffices ∀ n, p.safe (rounds p.t n) from this _
  intro n
  induction n with
  | zero =>
    refine ⟨pass_good he 0,?_,trivial⟩
    have hh : passWidth p.t 0 ≤ 8 := Nat.min_le_right _ _
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh)) (by decide)
  | succ n ih =>
    refine ⟨pass_good he (n+1),?_,ih⟩
    rw [head_rounds]
    exact jumps _ _

end RangeMode.Deep
