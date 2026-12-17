module

public import Sorting.TwoInsert
public import Sorting.Span

@[expose] public section

/-!
# An elementary saving uniform in the length of the known chain
-/

namespace Sorting.TwoInsert
noncomputable section
open Finset

variable {n N h : ℕ} {P : Promise n} {s : Finset (Fin n)}
  {x y : Fin n} {b : ℝ}

theorem lg_gap (hh : 2^h ≤ N) : (h:ℝ) ≤ lg (N:ℝ) := by
  exact (lg_two_pow h).symm.le.trans
    (lg_mono (by positivity) (by exact_mod_cast hh))

theorem beyond (hh : 9*2^h ≤ 8*N) : (h:ℝ)+1/6 ≤ lg (N:ℝ) := by
  have hv : (1:ℝ) ≤ lg ((9/8:ℝ)^6) := by
    apply le_trans (b := lg 2)
    · norm_num [lg,Real.logb_self_eq_one]
    · exact lg_mono (by norm_num) (by norm_num)
  rw [lg_pow] at hv
  norm_num only [Nat.cast_ofNat] at hv
  have hl : (9:ℝ)*↑((2:ℕ)^h) ≤ 8*N := by exact_mod_cast hh
  have hp : (0:ℝ) < ↑((2:ℕ)^h) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have he := lg_mono (mul_pos hp (by norm_num : 0 < (9/8:ℝ)))
    (show ↑((2:ℕ)^h)*(9/8:ℝ) ≤ N by linarith only [hl])
  rw [lg_mul hp (by norm_num),Nat.cast_pow,Nat.cast_ofNat,lg_two_pow] at he
  linarith only [hv,he]

theorem plain (hs : Known P s) (hx : x ∉ s) (hy : y ∉ insert x s)
    (cont : Next P (insert y (insert x s)) b) {i j : ℕ}
    (hi : s.card+1 ≤ 2^i) (hj : s.card+2 ≤ 2^j) :
    CanSort P (b + (j:ℝ) + i) := by
  apply insert_budget hx i P hs 0
  · intro r _;have := gap_le_card s x r;omega
  intro Q hQ hk
  apply insert_budget hy j Q hk 0 _ (cont.sub hQ)
  intro r _
  have := gap_le_card (insert x s) y r
  rw [card_insert_of_notMem hx] at this
  omega

theorem bounds {h : ℕ} (hs : Known P s) (hx : x ∉ s) (hy : y ∉ insert x s)
    (cont : Next P (insert y (insert x s)) b)
    (h₁ : 2^h ≤ s.card+1) (h₂ : s.card+1 < 2^(h+1)) :
    CanSort P (b + (ent (s.card+2)-ent s.card) + 5/3) := by
  have hl : (h:ℝ) ≤ lg (s.card+1 : ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using lg_gap h₁
  have hu : (h:ℝ) ≤ lg ((s.card:ℝ)+1+1) := by
    simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using lg_gap (h₁.trans (Nat.le_succ _))
  rw [ent_succ,ent_succ,Nat.cast_succ]
  by_cases ha : s.card+1 ≤ 2^h
  · apply (plain hs hx hy cont ha h₂).mono (fun _ h => h)
    rw [Nat.cast_succ];linarith only [hl,hu]
  by_cases hb : 9*2^h ≤ 8*(s.card+1)
  · have lo := beyond hb
    have hi := beyond (hb.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    rw [Nat.cast_succ] at lo
    rw [Nat.cast_succ,Nat.cast_succ] at hi
    apply (plain hs hx hy cont h₂.le h₂).mono (fun _ h => h)
    rw [Nat.cast_succ];linarith only [lo,hi]
  have hv : 3 ≤ h := by
    by_contra! ht
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ 2 by omega)
    norm_num at he
    omega
  obtain ⟨a,he⟩ : ∃ a : ℕ, h = a+3 := ⟨h-3,by omega⟩
  subst h
  let e := s.card+1-2^(a+3)
  have he : e ≤ 2^a := by
    unfold e;rw [pow_add] at hb ⊢;norm_num at hb ⊢;omega
  apply (near hs hx hy cont (by unfold e;omega) he).mono (fun _ h => h)
  push_cast at hl hu ⊢
  linarith only [hl,hu]

theorem pair (hs : Known P s) (hx : x ∉ s) (hy : y ∉ insert x s)
    (cont : Next P (insert y (insert x s)) b) :
    CanSort P (b + (ent (s.card+2)-ent s.card) + 5/3) :=
  bounds hs hx hy cont (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
    (Nat.lt_pow_succ_log_self (by decide) _)

end
end Sorting.TwoInsert
