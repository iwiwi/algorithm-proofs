module

public import Sorting.Pooling.Length
public import Sorting.Pooling.CDeliver

@[expose] public section

/-!
# The output requests fit into unit capacity even when powers overlap
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open Crown (seen)

variable {Z l w x V : ℝ} {j : ℕ} {s : Bool}

abbrev Choice (w : ℝ) := Bool × Power × Pt w
def left (i : Choice w) := (bins i.2.1:ℝ) * i.2.2.x
def right (i : Choice w) := (bins i.2.1:ℝ) * (i.2.2.x+w)
def cost (Z : ℝ) (i : Choice w) := frac i.1 Z i.2.2.x
def Admit (Z V : ℝ) (i : Choice w) :=
  Length Z 0 i.1 i.2.2.x ∧ i.2.1 ∈ scales i.2.2.x ∧ 2*right i ≤ V
instance (Z V : ℝ) (i : Choice w) : Decidable (Admit Z V i) := by
  unfold Admit;infer_instance

theorem bins_gap {q r : Power} (h : r < q) : 2*(bins r:ℝ) ≤ bins q := by
  suffices 2*bins r ≤ bins q by exact_mod_cast this
  unfold bins
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

theorem gap {i k : Choice w} (hh : 0 < w) (hi : seen (left i) (right i) x)
    (hk : seen (left k) (right k) x) (h : k.2.1 < i.2.1) : 2*i.2.2.x ≤ k.2.2.x := by
  have he : 2*i.2.2.x < k.2.2.x + w := by
    apply (mul_lt_mul_iff_of_pos_left (bins_p k.2.1)).mp
    have hu := mul_le_mul_of_nonneg_right (bins_gap h) (i.2.2.nn hh)
    unfold left at hi
    unfold right at hk
    linarith only [hu,hi.1,hk.2]
  have h₁ : 2*(i.2.2.idx.val:ℝ) < (k.2.2.idx.val:ℝ)+1 := by
    apply (mul_lt_mul_iff_of_pos_right hh).mp
    rw [mul_assoc,add_mul,one_mul]
    exact he
  have h₂ : 2*i.2.2.idx.val < k.2.2.idx.val+1 := by exact_mod_cast h₁
  have h₃ : 2*(i.2.2.idx.val:ℝ) ≤ k.2.2.idx.val := by exact_mod_cast
    (show 2*i.2.2.idx.val ≤ k.2.2.idx.val by omega)
  rw [Pt.x,Pt.x,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ hh.le

theorem common {i k : Choice w} (hh : 0 < w) (hi : seen (left i) (right i) x)
    (hk : seen (left k) (right k) x) (hs : i.1 = k.1) (hne : i ≠ k) :
    2*i.2.2.x ≤ k.2.2.x ∨ 2*k.2.2.x ≤ i.2.2.x := by
  rcases lt_trichotomy i.2.1 k.2.1 with h|h|h
  · exact Or.inr (gap hh hk hi h)
  · have h' : i.2.2 ≠ k.2.2 := fun he => hne (Prod.ext hs (Prod.ext h he))
    unfold left right at hi hk
    rw [h] at hi
    rcases Pt.distance hh h' with hu|hu
    · exact False.elim ((hi.2.trans_le (mul_le_mul_of_nonneg_left hu (bins_p _).le)).not_ge hk.1)
    · exact False.elim ((hk.2.trans_le (mul_le_mul_of_nonneg_left hu (bins_p _).le)).not_ge hi.1)
  · exact Or.inl (gap hh hi hk h)

theorem short_sum (hz : Scale Z) (hh : 0 < w) {u : Finset (Choice w)}
    (hs : ∀ i ∈ u, i.1 = true ∧ Admit Z V i ∧ seen (left i) (right i) x) :
    ∑ i ∈ u, cost Z i ≤ 69/100 := by
  have hc : u.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    by_contra he
    obtain ⟨h₁,h₂,h₃⟩ := hs i hi
    obtain ⟨h₄,h₅,h₆⟩ := hs k hk
    have hi' := h₂.1.bounds hz
    have hk' := h₅.1.bounds hz
    rw [h₁] at hi'
    rw [h₄] at hk'
    norm_num [lower,upper] at hi' hk'
    rcases common hh h₃ h₆ (h₁.trans h₄.symm) he with h|h <;>
      linarith only [h,hi'.1,hi'.2,hk'.1,hk'.2,hz.pos]
  have hu (i) (hi : i ∈ u) : cost Z i ≤ 69/100 :=
    (show cost Z i = _ by rw [cost,(hs i hi).1,fraction_short _ ((hs i hi).2.1.1.pos hz)]).le
  exact (sum_le_size hu).trans (mul_le_of_le_one_left (by norm_num) (by exact_mod_cast hc))


theorem long_bound (hz : Scale Z) (hh : 0 < w) {u : Finset (Choice w)} {v : ℝ}
    (hv : 0 ≤ v) (hc : ∀ i ∈ u, factor Z (i.2.2.x/2) ≤ v)
    (hs : ∀ i ∈ u, i.1 = false ∧ Admit Z V i ∧ seen (left i) (right i) x) :
    ∑ i ∈ u, cost Z i ≤ 69/100*v := by
  classical
  induction u using Finset.strongInductionOn generalizing v with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty];positivity
    obtain ⟨i,hi,hmin⟩ := u.exists_min_image (fun i => i.2.2.x) he
    obtain ⟨ha,hl,hy⟩ := hs i hi
    have hp := hl.1.pos hz
    have hd (k) (hk : k ∈ u.erase i) : factor Z (k.2.2.x/2) ≤ factor Z i.2.2.x := by
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      have h := hs k hk
      apply factor_anti hz hp
      rcases common hh hy h.2.2 (ha.trans h.1.symm) (Ne.symm hne) with h'|h' <;>
        linarith only [h',hmin k hk,hp]
    have hu := ih _ (erase_ssubset hi) (factor_nn hz hp) hd
      (fun k hk => hs k (mem_of_mem_erase hk))
    rw [←add_sum_erase _ _ hi,cost,ha,fraction_long hz hp]
    change 69/100*(_-_) + (∑ i ∈ u.erase i, cost Z i) ≤ 69/100*v
    linarith only [hu,hc i hi]

theorem unit_cap (hz : Scale Z) (hh : 0 < w) {u : Finset (Choice w)}
    (hs : ∀ i ∈ u, Admit Z V i) (x : ℝ) :
    (∑ i ∈ u, if seen (left i) (right i) x then cost Z i else 0) ≤ 1 := by
  rw [←sum_filter,←sum_filter_add_sum_filter_not _ (fun i => i.1 = true)]
  have h₁ (i : Choice w) (hi : i ∈ (u.filter fun i => seen (left i) (right i) x).filter
      fun i => i.1 = true) : i.1 = true ∧ Admit Z V i ∧ seen (left i) (right i) x :=
    ⟨(mem_filter.mp hi).2,hs i (mem_filter.mp (mem_filter.mp hi).1).1,
      (mem_filter.mp (mem_filter.mp hi).1).2⟩
  have h₂ (i : Choice w) (hi : i ∈ (u.filter fun i => seen (left i) (right i) x).filter
      fun i => ¬i.1 = true) : i.1 = false ∧ Admit Z V i ∧ seen (left i) (right i) x :=
    ⟨Bool.eq_false_iff.mpr (mem_filter.mp hi).2,hs i (mem_filter.mp (mem_filter.mp hi).1).1,
      (mem_filter.mp (mem_filter.mp hi).1).2⟩
  have he := long_bound hz hh (by norm_num : (0:ℝ) ≤ 44/100) (fun i hi =>
    Length.last (by rw [←(h₂ i hi).1];exact (h₂ i hi).2.1.1) hz) h₂
  exact (add_le_add (short_sum hz hh h₁) he).trans (by norm_num)


end
end Sorting.Pooling.Fold
