module

public import Sorting.Pooling.Pilot

@[expose] public section

/-!
# Selecting one full group on a long outcome
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open scoped Classical
open Fold
namespace Pass
variable {B h Z M σ : ℝ} {j : ℕ} {I Ω Q : Type} (a : Pass B h Z M σ j)
  {x : Lot I (Label h j)} {u v : Finset I} {w : Label h (j+1) → ℝ}
  {g : I → Ω → ℝ} {P : Ω → Prop} {f : Ω → Q → Bool}
  {z : Span} {d : ℕ} {p : I}

structure Group (x : Lot I (Label h j)) (u : Finset I) (p : I)
    (w : Label h (j+1) → ℝ) (z : Span) where
  y : Finset I
  label : Label h j
  sub : y ⊆ u
  dis : p ∉ y
  size : y.card = a.r.m
  valid : On Z j label.2
  has : ∀ i ∈ y, x.f i = label ∧ Fits a.r.γ a.r.ρ label (x.z i)
  across : ∀ i ∈ y, Across B (bias a.r a.s w label) z (x.z i)
  wide : z.Within 1
  low : 4809/10000 ≤ (a.r.R:ℝ)*z.len
  high : (a.r.R:ℝ)*z.len ≤ 4871/10000
  o : Offers a.s a.r.n label w z a.r.K

theorem select (hx : a.process.Fits x) (hu : u ⊆ x.u) (hp : p ∈ x.v)
    (hs : ∀ i, Ready B (x.z i)) (hw : ∀ i, In01 (w i)) (hz : z.Within 1)
    (hl : 4809/10000 ≤ (a.r.R:ℝ)*z.len) (hh : (a.r.R:ℝ)*z.len ≤ 4871/10000)
    {i : I} (hi : i ∈ full x u a.r.κ a.r.m) (hc : |z.mid-a.request x w i| ≤ B/10^27) :
    Nonempty (a.Group x u p w z) := by
  obtain ⟨hi,y,hy,he,hb⟩ := group_of_full hi a.r.kp (fun i _ => hs i)
  have hm := a.r.bias_le a.s hw (x.f i)
  have hv : On Z j (x.f i).2 := Setup.quota_valid (Lot.allowed a.mp.le hx.2.2 (hu hi))
  have ht := a.r.fine_located (hs _) (hx.2.1 _ (hu hi)) hm hl hh hc
  obtain ⟨o⟩ := offers a.s ht a.r.noise hw
  have hf (k) (hk : k ∈ y) : Fits a.r.γ a.r.ρ (x.f i) (x.z k) := by
    rw [← (hb k hk).1]
    exact hx.2.1 _ (hu (hy hk))
  refine ⟨⟨y,x.f i,hy,fun he => disjoint_left.mp hx.1 (hu (hy he)) hp,
    he,hv,fun k hk => ⟨(hb k hk).1,hf k hk⟩,?_,hz,hl,hh,o⟩⟩
  intro k hk
  exact a.r.across hm (hs k) (a.r.min_length a.s (Nat.le_of_succ_le a.hj) hv (hf k hk))
    hh hc (hb k hk).2.1 (hb k hk).2.2

end Pass

end
end Sorting.Pooling.Gear
