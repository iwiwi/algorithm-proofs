module

public import Sorting.Pooling.Compensate

@[expose] public section

/-!
# A pass at a fixed depth with unit cost charged per spent pivot
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open scoped Classical
open Fold

structure Pass (B h Z M σ : ℝ) (j : ℕ) where
  r : Rig B h
  s : Setup Z h
  hj : j+1 ≤ 6
  mp : 0 < M
  sp : 0 < σ

namespace Pass
variable {B h Z M σ : ℝ} {j : ℕ} {I : Type} (a : Pass B h Z M σ j)
  {x : Lot I (Label h j)} {u v : Finset I} {w : Label h (j+1) → ℝ}

def process : Process (Label h j) (Label h (j+1)) where
  B := B
  price := a.r.price
  extra := a.r.X
  error := B/10000
  group := a.r.m
  scale := σ
  pp := a.r.price_p.le
  ep := div_nonneg a.r.bp.le (by norm_num)
  gp := Nat.cast_nonneg _
  sp := a.sp
  pre := Fits a.r.γ a.r.ρ
  post := Fits a.r.γ a.r.ρ
  k := a.s.route a.r.n j
  kernel := a.s.route_kernel a.r.n j
  plan := M • quotaAt Z j
  aim := M • quotaAt Z (j+1)
  nn := fun i => mul_nonneg a.mp.le (a.s.quota_nn a.hj i)
  covers := by
    rw [move_smul]
    exact fun d => mul_le_mul_of_nonneg_left (a.s.route_covers a.r.n a.hj d) a.mp.le

def stop (x : Lot I (Label h j)) (u v : Finset I) : Prop :=
  10^10*((full x u a.r.κ a.r.m).card:ℝ) < M ∨ ¬Stock a.r.H a.r.G v x.z

def request (x : Lot I (Label h j)) (w : Label h (j+1) → ℝ) (i : I) :=
  desired (bias a.r a.s w (x.f i)) (x.z i)

theorem available [DecidableEq I] (hx : a.process.Fits x) (hu : u ⊆ x.u)
    (hn : ¬a.stop x u v) (hw : ∀ i, In01 (w i)) (hz : ∀ i, Ready B (x.z i)) :
    ∃ p ∈ v, ∃ t ⊆ full x u a.r.κ a.r.m, ∃ z : ℕ → ℝ,
      (x.z p).lo = 0 ∧
      (∃ k, High.Pivot a.r.H k a.r.G (x.z p).hi) ∧
      Lines.Walk a.r.G (Lines.short a.r.G a.r.b (x.z p).hi)
         (Lines.wide a.r.G a.r.b (x.z p).hi) t
         (fun i => (a.r.R:ℝ)*a.request x w i) z ∧
      (a.r.R:ℝ)*(x.z p).hi ≤ z a.r.R := by
  unfold stop at hn
  obtain ⟨hm,ks,hk,hs,hv⟩ := (show M ≤ 10^10*((full x u a.r.κ a.r.m).card:ℝ) ∧
      Stock a.r.H a.r.G v x.z by push Not at hn;exact hn)
  have hi : full x u a.r.κ a.r.m ⊆ x.u := (filter_subset _ _).trans hu
  obtain ⟨t,ht,hd⟩ := dense a.s (Nat.le_of_succ_le a.hj) a.mp hx.2.2 hi hm
    a.r.big a.r.many a.r.wide (a.request x w)
    (fun i h => a.r.request_close (hz i) (hx.2.1 _ (hi h)) (a.r.bias_le a.s hw _))
  obtain ⟨k,he,ho⟩ := High.slots a.r.scale hd a.r.εp a.r.fast hk hs
  obtain ⟨p,hp,hp',h₀⟩ := hv _ he
  obtain ⟨z,h₁,h₂⟩ := ho _ h₀
  exact ⟨p,hp,t,ht,z,hp',⟨k,h₀⟩,h₁,h₂⟩

def path (x : Lot I (Label h j)) (p : I) (u : Finset I)
    (w : Label h (j+1) → ℝ) (z : Span) (d : ℕ) :=
  z.Within 1 ∧ 4809/10000 ≤ (a.r.R:ℝ)*z.len ∧ (a.r.R:ℝ)*z.len ≤ 4871/10000 ∧
  ((d:ℝ)+lg z.len-lg (x.z p).hi ≤ -(a.r.b*a.r.G^2) ∨
    ((d:ℝ)+lg z.len-lg (x.z p).hi ≤ 2*(a.r.b*a.r.G^10) ∧
      ∃ i ∈ full x u a.r.κ a.r.m, |z.mid-a.request x w i| ≤ B/10^27))

end Pass

end
end Sorting.Pooling.Gear
