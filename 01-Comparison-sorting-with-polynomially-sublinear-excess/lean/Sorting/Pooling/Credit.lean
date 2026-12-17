module

public import Sorting.Pooling.Program

@[expose] public section

/-!
# Allocating a sixth of the cumulative pivot savings to each pass
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
open Fold Gear
namespace Program
variable {Z B M h σ C : ℝ} (q : Program Z B M h σ)
  {I Ω Q : Type} {f : Ω → Q → Bool} {g : I → Ω → ℝ} {P : Ω → Prop} {ω : Ω}
  {j d e : ℕ}

def credit (q : Program Z B M h σ) (j : ℕ) (c : ℝ) := (6-(j:ℝ))*q.r.X/6*c

def Available (q : Program Z B M h σ) (C : ℝ) (v : Finset I) (z : I → Span) : Prop :=
  (v.card:ℝ) ≤ C ∧
    Reserve q.r.H q.r.G ((q.N:ℝ)/10000-(C-v.card)) v z

variable {u v y : Finset I} {s t : I → Span}

theorem keep (hv : q.Available C v s) (hy : y ⊆ v)
    (ht : ∀ i ∈ y, t i = s i) : q.Available C y t := by
  exact ⟨(Nat.cast_le.mpr (card_le_card hy)).trans hv.1,
    hv.2.keep hy ht (by linarith)⟩

theorem withdraw (_hj : j+1 ≤ 6) (_hv : q.Available C v s) (hy : y ⊆ v) :
    q.credit (j+1) (C-y.card) + (q.r.X/6)*(C-y.card) ≤
      q.credit j (C-v.card) + q.r.X*((v.card:ℝ)-y.card) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hy)
  have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hc)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) q.r.xp.le)
  rw [credit,credit,Nat.cast_succ]
  linarith only [hh]

theorem unused [DecidableEq I] {x : Lot I (Label h j)}
    (hj : j+1 ≤ 6) (hu : (u.card:ℝ) ≤ M) (hv : q.Available C x.v x.z) (hy : y ⊆ x.v)
    (he : (q.pass hj).stop x u y) :
    q.r.price*u.card ≤ 2*B*M/10^10 + (q.r.X/6)*(C-y.card) := by
  have hp := mul_le_mul q.r.price_le hu (Nat.cast_nonneg _) q.r.bp.le
  rcases he with he|he
  · have hh := (q.lateThin j (Nat.le_of_succ_le hj)).left
      (x := x) (u := u) (le_of_lt he)
    have hn : (y.card:ℝ) ≤ C := (Nat.cast_le.mpr (card_le_card hy)).trans hv.1
    exact (mul_le_mul q.r.price_le hh (Nat.cast_nonneg _) q.r.bp.le).trans
      (by linarith only [mul_nonneg q.r.xp.le (sub_nonneg.mpr hn)])
  · have hh : (q.N:ℝ)/10000 ≤ C-y.card := by
      apply le_of_not_gt
      intro hn
      exact he (hv.2 y hy (by linarith only [hn]))
    linarith only [hp,q.wins,mul_le_mul_of_nonneg_left hh q.r.xp.le,q.pay]

variable [Fintype I]

def Stage (q : Program Z B M h σ) (C : ℝ) (j : ℕ) (g : I → Ω → ℝ) (ω : Ω)
    (x : Lot I (Label h j)) (d : ℕ) :=
  Proper B g ω x.z ∧ Disjoint x.u x.v ∧ q.Available C x.v x.z ∧
    x.has (Fits q.r.γ q.r.ρ) ∧ x.counts ≤ M • quotaAt Z j ∧
    (d:ℝ)+total B x.z+q.r.price*loss (M • quotaAt Z j-x.counts)+q.credit j (C-x.v.card)
      ≤ B*M+(151+(j:ℝ))*B*M/100000

end Program

end
end Sorting.Pooling
