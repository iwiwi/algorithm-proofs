module

public import Sorting.Pooling.Design

@[expose] public section

/-!
# Quantitative insertion for any logarithmic mesh policy
-/

namespace Sorting.Pooling
open Finset

noncomputable section

namespace Policy
variable (q : Policy)

variable {N : ℝ}

def frame (hn : (q.h:ℝ) ≤ N) : Frame :=
  have hg := Nat.cast_pos (α := ℝ) |>.mpr q.gp
  have hw : q.m + (1:ℝ) ≤ N/q.G := by
    rw [le_div_iff₀ hg,mul_comm]
    simpa only [h,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hn
  have hp : 0 < N/q.G := (by positivity : (0:ℝ)<q.m+1).trans_le hw
  { c := q.c
    θ := q.θ
    b := q.b
    G := q.G
    J := q.J
    H := q.H
    X := q.X
    m := q.m
    w := N/q.G
    cut := q.cut (N/q.G)
    Z := q.Z (N/q.G)
    θp := q.θp
    bp := q.bp
    b1 := q.b1
    zp := q.zp hp
    X5 := q.X5
    gp := hg
    h1 := q.H1
    logsize := q.logsize
    w_big := hw
    w_min := q.minLength.trans ((le_add_of_le_of_nonneg
      (Nat.cast_le.mpr q.tm) zero_le_one).trans hw)
    enough := by rw [q.raw_eq hp];exact q.budget
    decrease := by rw [q.raw_eq hp];exact q.decrease
    margin := by rw [q.raw_eq hp];exact q.margin
    output := le_rfl
    cn := q.cn hp
    floor := q.finish' hp
    solve := q.solve }

theorem batch : BatchBound q.m q.h (q.raw+1/q.t) := by
  intro n r u P b h hm hd hr cont
  have hN : (q.h:ℝ) ≤ (r.card:ℝ) + 1 :=
    (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  let s := q.frame hN
  have hNs : s.N = r.card + (1:ℝ) :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr q.gp).ne'
  have hsp : s.spare ≤ (q.m:ℝ)/q.t := by
    rw [le_div_iff₀ q.pos,Frame.spare]
    unfold Tray
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change ((((q.G+1)*(q.J+1):ℕ):ℝ) * ((q.H:ℝ)*2)) * q.t ≤ (q.m:ℝ)
    exact_mod_cast q.cell_cost
  have he : s.value s.N ≤ q.raw := by
    exact (tan_le q.bp (s.base_p s.np)).trans_eq (q.raw_eq s.wp)
  apply (Frame.batch_priced (s := s) hd hm hr hNs cont).mono (fun _ h => h)
  change b + (q.m:ℝ) * (lg (r.card + 1:ℝ) + s.value s.N) + s.spare ≤ _
  have hle := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) q.m)
  rw [mul_add (q.m:ℝ),mul_add (q.m:ℝ) q.raw,← mul_div_assoc,mul_one]
  linarith only [hle,hsp]

theorem insert {n j : ℕ} {r : Finset (Fin n)} {P : Promise n} (hr : Known P r)
    (hj : j = n-r.card) (hx : q.t^degree q.k q.c.p ≤ j) :
    CanSort P (ent n - ent r.card + (j:ℝ)*(q.raw + 2/q.t)) := by
  have hp := q.pos
  have hp' : 0 < q.raw := by unfold raw;positivity
  have hh := BatchBound.schedule (m := q.m) (h := q.h)
    (e := q.raw+1/q.t) q.batch q.mp (by positivity) hr
  apply hh.mono (fun _ h => h)
  have hold : ((q.h:ℝ)+q.m) ≤ (j:ℝ)/q.t := by
    rw [le_div_iff₀ hp]
    exact_mod_cast q.overhead.trans hx
  have hlt : ((q.h-r.card:ℕ):ℝ) ≤ q.h := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hje : (j:ℝ) = (n:ℝ)-r.card := by rw [hj,Nat.cast_sub (card_le_n _)]
  unfold Sorting.budget
  rw [← hje]
  simp only [div_eq_mul_inv] at hold ⊢
  linarith only [hold,hlt]

end Policy

end
end Sorting.Pooling
