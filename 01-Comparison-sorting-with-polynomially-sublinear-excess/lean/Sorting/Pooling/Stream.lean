module

public import Sorting.Pooling.Tally

@[expose] public section

/-!
# Adaptive transfers inside a comparison tree
-/

namespace Sorting.Pooling
open Finset

noncomputable section

/-- All state, including outstanding intervals, remains in S. An operation
may deliver to any part of the output population and consume any part of
the input. Even a step consuming no input must decrease the rank. -/
structure Stream (A D S Ω : Type) [Fintype A] [Fintype D] where
  k : A → D → ℝ
  kernel : Kernel k
  valid : Ω → S → Prop
  done : S → Prop
  rank : S → ℕ
  left : S → A → ℝ
  made : S → D → ℝ
  charge : S → ℝ
  price : ℝ
  error : ℝ
  group : ℝ
  scale : ℝ
  pp : 0 ≤ price
  ep : 0 ≤ error
  gp : 0 ≤ group
  sp : 0 < scale
  left_nn : ∀ s i, 0 ≤ left s i

namespace Stream
variable {A D S Ω Q : Type} [Fintype A] [Fintype D] (r : Stream A D S Ω)
  {s z : S} {f : Ω → Q → Bool} {P : Ω → Prop} {w q : D → ℝ} {d : ℕ}

def mass (s : S) := ∑ i, r.left s i
def rate := r.error + r.price*r.group/r.scale
def gap (q : D → ℝ) (s : S) := q - move (r.left s) r.k - r.made s
def potential (q : D → ℝ) (s : S) :=
  r.charge s + r.price*regret r.scale (r.gap q s) + r.rate*r.mass s

def Step (w : D → ℝ) (s : S) (ω : Ω) (z : S) (d : ℕ) : Prop :=
  r.valid ω z ∧ r.rank z < r.rank s ∧ r.left z ≤ r.left s ∧
  r.mass s - r.mass z ≤ r.group ∧
  Capped (r.made z-r.made s) (r.mass s-r.mass z) ∧
  (d:ℝ)+r.charge z-r.charge s ≤ r.error*(r.mass s-r.mass z) +
    r.price*(value w (r.made z-r.made s)-value w (move (r.left s-r.left z) r.k))

def Works (f : Ω → Q → Bool) (P : Ω → Prop) : Prop :=
  ∀ s, ¬r.done s → ∀ w : D → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
   ∀ U : Ω → Prop, (∀ ω, U ω → P ω) → (∀ ω, U ω → r.valid ω s) →
      Game f U (r.Step w s)

theorem mass_nn (s : S) : 0 ≤ r.mass s := sum_nonneg fun i _ => r.left_nn s i
theorem rate_nn : 0 ≤ r.rate :=
  add_nonneg r.ep (div_nonneg (mul_nonneg r.pp r.gp) r.sp.le)

theorem amortize {ω : Ω} (h : r.Step (prices r.scale (r.gap q s)) s ω z d) :
    (d:ℝ)+r.potential q z ≤ r.potential q s := by
  obtain ⟨_,_,hl,hm,hy,hc⟩ := h
  have hq : Capped (r.left s-r.left z) (r.mass s-r.mass z) := by
    refine ⟨fun i => sub_nonneg.mpr (hl i),?_⟩
    simp only [Pi.sub_apply,sum_sub_distrib,mass,le_refl]
  have he := price_step r.sp r.pp (r.kernel.mass hq) hy hm hc
  have hg : r.gap q s+(move (r.left s-r.left z) r.k-(r.made z-r.made s)) = r.gap q z := by
    rw [gap,gap,move_sub]
    abel
  rw [hg] at he
  unfold potential rate
  linarith only [he]

theorem play (hw : r.Works f P) (q : D → ℝ)
    (hu : ∀ ω, P ω → r.valid ω s) :
    Game f P (fun ω z d => r.valid ω z ∧ r.done z ∧
      (d:ℝ)+r.potential q z ≤ r.potential q s) := by
  induction hk : r.rank s using Nat.strong_induction_on generalizing s P with
  | ind k ih =>
    by_cases hd : r.done s
    · exact Game.done s fun ω h => ⟨hu ω h,hd,by simp⟩
    let w := prices r.scale (r.gap q s)
    apply (hw s hd w (prices_ok _ _) P (fun _ h => h) hu).bind
    intro z d
    let U := fun ω => P ω ∧ r.Step w s ω z d
    by_cases hz : r.rank z < k
    · have hw' : r.Works f U := fun a ha y hy R hR =>
        hw a ha y hy R (fun ω hω => (hR ω hω).1)
      apply (ih _ hz (s := z) hw' (fun _ h => h.2.1) rfl).mono (fun _ h => h)
      intro ω h x e hx
      refine ⟨hx.1,hx.2.1,?_⟩
      rw [Nat.cast_add,add_assoc]
      exact (add_le_add le_rfl hx.2.2).trans (r.amortize h.2)
    · exact Game.done s fun ω h => (hz (h.2.2.1.trans_eq hk)).elim

theorem left_loss (s : S) : loss (move (r.left s) r.k) ≤ r.mass s := by
  have h := r.kernel.contract (r.left s) 0
  rw [move_zero,sub_zero,sub_zero] at h
  apply h.trans
  exact sum_le_sum fun i _ => (max_eq_right (r.left_nn s i)).le

theorem conclude {x : D → ℝ} {h : A → ℝ} {e : ℝ} (hq : loss (x-move h r.k) ≤ e)
    (h₀ : r.made s = 0)
    (hc : (d:ℝ)+r.potential (move (r.left s) r.k) z ≤ r.potential (move (r.left s) r.k) s) :
    (d:ℝ)+r.charge z+r.price*loss (x-r.made z) ≤ r.charge s+r.rate*r.mass s+
      r.price*(e+loss (h-r.left s)+r.mass z+Fintype.card D*(r.scale/2)) := by
  let q := move (r.left s) r.k
  have hgap : r.gap q s = 0 := by simp [gap,q,h₀]
  have hq' : loss (x-(q-move (r.left z) r.k)) ≤ e+loss (h-r.left s)+r.mass z := by
    have he := loss_add (x-q) (move (r.left z) r.k)
    rw [show x-q+move (r.left z) r.k = x-(q-move (r.left z) r.k) by abel] at he
    exact he.trans (add_le_add (r.kernel.shortfall hq (r.left s)) (r.left_loss _))
  change (d:ℝ)+r.potential q z ≤ r.potential q s at hc
  rw [potential,potential,hgap,regret_zero] at hc
  have he : (d:ℝ)+r.charge z+r.price*regret r.scale (r.gap q z) ≤ r.charge s+r.rate*r.mass s :=
    by linarith only [hc,mul_nonneg r.rate_nn (r.mass_nn z)]
  exact price_finish r.sp r.pp he hq'

/-- The transfer inequality is guaranteed simultaneously on all paths of
one tree. The second term in the price is the previous shortage and the
third is the entire unused input population. -/
theorem transfer {x : D → ℝ} {h : A → ℝ} {e : ℝ} (hw : r.Works f P)
    (hu : ∀ ω, P ω → r.valid ω s) (h₀ : r.made s = 0)
    (hq : loss (x-move h r.k) ≤ e) :
    Game f P (fun ω z d => r.valid ω z ∧ r.done z ∧
      (d:ℝ)+r.charge z+r.price*loss (x-r.made z) ≤ r.charge s+r.rate*r.mass s+
        r.price*(e+loss (h-r.left s)+r.mass z+Fintype.card D*(r.scale/2))) :=
  (r.play hw (move (r.left s) r.k) hu).mono (fun _ h => h)
    fun _ _ _ _ h => ⟨h.1,h.2.1,r.conclude hq h₀ h.2.2⟩



end Stream

end
end Sorting.Pooling
