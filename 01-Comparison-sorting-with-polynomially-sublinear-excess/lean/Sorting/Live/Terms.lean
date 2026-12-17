module

public import Sorting.Live.Loop

@[expose] public section

/-!
# Conditions for a local search with a geometric length mesh
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

/-- A local comparison tree is used at the slightly enlarged length L j.
Its budget includes the extra cut enforcing descent along levels. -/
structure Terms (q : Board) (j : q.Level) where
  c : Params
  θ : ℝ
  B : ℝ
  tp : 0 < θ
  bp : 0 < B
  price : q.price j = lg (q.D j) + B
  pad : 2*q.t*(q.H+1:ℝ) ≤ q.L j * (c.rate*B)^c.p
  margin : 1/q.t ≤ c.rate*B
  debt : 9/q.t + B*((4:ℝ)^θ-1) ≤ c.gain*(c.rate*B)
  cover : ∀ d : ℝ, 0 < d → d ≤ q.L j/2 →
    1 ≤ B*(q.L j/d)^θ ∨
      ∃ i < j, d ≤ q.D i ∧ q.price i ≤ lg d + B*(q.L j/d)^θ + 1/q.t
  solve : ∀ {n : ℕ} {r g : Finset (Fin n)} {P : Promise n} {a : ℝ},
    Known P r → Disjoint r g → g.card = q.H → (∀ ρ, P ρ → Input r g a j ρ) →
    Game answer P (fun ρ (o : ↥g → Ticket) d =>
      ValidRound c θ (q.L j) B o d ∧
      ∀ i : ↥g, a+(o i).lo ≤ (gap r i ρ:ℝ) ∧
        (gap r i ρ:ℝ) < a + (o i).lo + (o i).len)

theorem lp (q : Board) (j : q.Level) : 0 < q.L j := by
  unfold L
  linarith only [q.wp j,q.dp j]

theorem prep (q : Board) (j : q.Level) :
    lg (q.L j) ≤ lg (q.D j) + 4/q.t :=
  lg_pad (q.dp j) (q.lp j) q.pos le_rfl (q.tw j).le

namespace Terms
variable (s : Terms q j) {z : Ticket} {d : ℝ}

def bill (d : ℝ) := lg d + s.B*(q.L j/d)^s.θ

def overhead := 4/(q.t:ℝ)+s.B*((4:ℝ)^s.θ-1)

theorem over : 4/(q.t:ℝ) ≤ s.overhead :=
  le_add_of_nonneg_right (mul_nonneg s.bp.le (sub_nonneg.mpr
    (Real.one_le_rpow (by norm_num) s.tp.le)))

theorem nonneg : 0 ≤ s.overhead :=
  (div_nonneg (by norm_num) q.pos.le).trans s.over

theorem fall (hd : 0 < d) (hv : d ≤ q.L j) (h : q.L j/2 < d) :
    1 + s.bill (d/2) ≤ s.bill d + s.B*((4:ℝ)^s.θ-1) := by
  have hh : q.L j / (d/2) ≤ 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [h])
  have he := Real.rpow_le_rpow (div_nonneg (q.lp j).le (by positivity)) hh s.tp.le
  have hl : lg (d/2) = lg d-1 := by
    have hh : lg (d/2) = lg d-lg 2 := Real.logb_div hd.ne' (by norm_num)
    rw [hh,show lg 2 = 1 by simpa using lg_two_pow 1]
  unfold bill
  rw [hl]
  have hp := Real.one_le_rpow ((one_le_div hd).mpr hv) s.tp.le
  linarith only [mul_le_mul_of_nonneg_left he s.bp.le,mul_le_mul_of_nonneg_left hp s.bp.le]

end Terms

end
end Sorting.Live.Board
