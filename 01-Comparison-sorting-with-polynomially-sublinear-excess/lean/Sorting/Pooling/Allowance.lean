module

public import Sorting.Pooling.Pivot

@[expose] public section

/-!
# Bounds on the costs of smoothing, rounding counts and one unfinished group
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical

structure Allowance (B M σ a m : ℝ) (D : Type) [Fintype D] : Prop where
  group : a*m ≤ B*M/10^9
  rate : a*m/σ ≤ B/10^9
  side : a*(Fintype.card D*(σ/2) + Fintype.card D) ≤ B*M/10^9

def Thin (M κ n : ℝ) (A : Type) [Fintype A] :=
  (Fintype.card A:ℝ)*(Fintype.card (Bucket κ):ℝ)^2*n ≤ M/10^10

variable {A D I Ω : Type} [Fintype A] [Fintype D] [Fintype I]
  {B M κ : ℝ} {n : ℕ} {x : Lot I A} {y : Lot I D} {a : Process A D}
  {g : I → Ω → ℝ} {stop : Finset I → Finset I → Prop} {d : ℕ} {ω : Ω}

omit [Fintype D] [Fintype I] in
theorem Thin.left [DecidableEq I] {u : Finset I} (h : Thin M κ n A)
    (hu : 10^10*((full x u κ n).card:ℝ) ≤ M) : (u.card:ℝ) ≤ 2*M/10^10 := by
  unfold Thin at h
  linarith only [h,hu,full_bound (u := u) (a := x) (κ := κ) (n := n)]

theorem Process.charge_le (ha : Allowance a.B M a.scale a.price a.group D)
    (hm : (Fintype.card I:ℝ) = M) (hx : a.Done x g stop ω y d) :
    ∃ u ⊆ x.u, stop u y.v ∧
      (d:ℝ)+total a.B y.z + a.price*loss (a.aim-y.counts) +
          a.extra*((x.v.card:ℝ)-y.v.card) ≤
        total a.B x.z + a.price*loss (a.plan-x.counts) +
          a.error*x.u.card + 2*(a.B*M)/10^9 + a.price*u.card := by
  obtain ⟨u,hu,hs,he⟩ := hx.2.2.2.2
  have hf : (x.u.card:ℝ) ≤ M := hm ▸ Nat.cast_le.mpr (card_le_univ _)
  have hp := div_nonneg (mul_nonneg a.pp a.gp) a.sp.le
  have hh := mul_le_mul ha.rate hf (Nat.cast_nonneg _) (hp.trans ha.rate)
  unfold rate sideCost at he
  exact ⟨u,hu,hs,by linarith only [hh,he,ha.side]⟩

variable {v : Finset I} {z : I → Span} {σ δ α N : ℝ} {r : Crown.Request D 1} {J : ℕ}

omit [Fintype A] [Fintype D] [Fintype I] in
theorem raw_loss (hv : (v.card:ℝ) ≤ N) (z : I → Span) :
    loss ((fun _ : Unit => N) - (raw v z).counts) = N-v.card := by
  rw [loss_of_le (show (raw v z).counts ≤ fun _ => N from
    fun i => (counts_raw _ _ i).le.trans hv)]
  simp [counts_raw]

omit [Fintype A] in
theorem draw_cost {h : Crown.Fits r B 1 α δ J} {hn : 0 ≤ N} {hs : 0 < σ}
    (ha : Allowance B M σ α (Tourney.size J) D) (hm : (Fintype.card I:ℝ) = M)
    (hv : (v.card:ℝ) ≤ N)
    (hx : (draw h hn hs).Done (raw v z) g (smallGroup (Tourney.size J)) ω y d) :
    (d:ℝ)+total B y.z + α*loss (N • Fold.distribute r id-y.counts) ≤
      total B z + α*(N-v.card)+Crown.error B α*v.card + 3*(B*M)/10^9 := by
  obtain ⟨u,_,hu,he⟩ := Process.charge_le ha hm hx
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (show u.card < Tourney.size J from hu).le) h.pos.le
  dsimp only [draw] at he
  rw [raw_loss hv] at he
  dsimp only [raw] at he
  linarith only [he,hh,ha.group]

end
end Sorting.Pooling
