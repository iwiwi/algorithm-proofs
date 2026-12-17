module

public import Sorting.Stock

@[expose] public section

/-!
# Local size and precision requirements for the stock operations
-/

namespace Sorting.Stock
noncomputable section
open Finset Tourney

structure InitialRules (c : Spec) : Prop where
  gp : 0 < c.group
  gt : c.group*size c.top ≤ c.cap
  entry : Budget c.top c.B c.θ (c.h.b*first) (blur c.h.P) c.η true
  whole : Budget c.top c.B c.θ (c.h.b*second) (blur c.h.P) c.η false
  precise : c.h.direct = true → 10*c.h.w ≤ c.h.b*c.h.T/100

structure LocalRules (c : Spec) : Prop where
  staged : c.h.direct = false
  gp : 0 < c.group
  mp : 0 < c.m
  gm : c.group*c.m ≤ c.cap
  gt : c.group*size c.top ≤ c.cap
  big : 10^25 ≤ c.g
  long : 1000*c.g^6 ≤ c.h.R
  scales : Lines.Scale c.H c.J c.g
  rd : ∃ r : ℕ, c.h.R = 2^r
  kd : ∃ k : ℕ, c.K = 2^k
  gran : 4*(c.h.L:ℝ) ≤ c.h.R*(c.K:ℝ)
  entry : Budget c.top c.B c.θ (c.h.b*first) (blur c.h.P) c.η true
  pivot : Budget c.top c.B c.θ (c.h.b*first) (blur c.H) c.η true
  whole : Budget c.top c.B c.θ (c.h.b*second) (blur c.h.P) c.η false
  star : ∀ dir, Jitter.Rules c.h.R c.K c.m c.g c.h.b c.B c.θ (c.ν dir) (c.q dir)
  close : ∀ dir, c.η+8/c.g/c.h.R ≤ c.ν dir/10000000
  fine : ∀ dir, c.ν dir/10000000 ≤ c.h.e

variable {I : Type} [Fintype I] {c : Spec} {τ : I → Tag} {r : Tag} {m : ℕ}

theorem LocalRules.initial (h : LocalRules c) : InitialRules c :=
  ⟨h.gp,h.gt,h.entry,h.whole,by simp [h.staged]⟩

theorem InitialRules.tc (h : InitialRules c) : size c.top ≤ c.cap :=
  (Nat.le_mul_of_pos_left _ h.gp).trans h.gt

theorem LocalRules.mc (h : LocalRules c) : c.m ≤ c.cap :=
  (Nat.le_mul_of_pos_left _ h.gp).trans h.gm

theorem LocalRules.cp (h : LocalRules c) : 0 < c.cap := h.mp.trans_le h.mc

theorem loaded.nonempty (h : loaded c τ r) (hc : LocalRules c) :
    (bin τ r).Nonempty := card_pos.mp (hc.cp.trans_le h)

theorem grouping (hc : InitialRules c) (hr : loaded c τ r) (hm : c.group*m ≤ c.cap)
    (f : I → ℝ) (hf : ∀ i ∈ bin τ r, 0 ≤ f i ∧ f i < 1) :
    ∃ v ⊆ bin τ r, v.card = m ∧ ∀ i ∈ v, ∀ j ∈ v, |f i-f j| ≤ c.η := by
  let p := fun i => tile c.group (f i)
  have ht : Set.MapsTo p ↑(bin τ r) ↑(range c.group) :=
    fun i hi => tile_range hc.gp (hf i hi).1 (hf i hi).2
  have he : ∑ _ ∈ range c.group, m ≤ (bin τ r).card := by
    rw [sum_const,card_range,smul_eq_mul]
    exact hm.trans hr
  rw [card_eq_sum_card_fiberwise ht] at he
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hc.gp.ne') he
  obtain ⟨v,hv,hvm⟩ := exists_subset_card_eq ha
  have hs : v ⊆ bin τ r := hv.trans (filter_subset _ _)
  refine ⟨v,hs,hvm,?_⟩
  intro i hi j hj
  exact tile_close hc.gp (hf i (hs hi)).1 (hf j (hs hj)).1
    ((mem_filter.mp (hv hi)).2.trans (mem_filter.mp (hv hj)).2.symm)

end
end Sorting.Stock
