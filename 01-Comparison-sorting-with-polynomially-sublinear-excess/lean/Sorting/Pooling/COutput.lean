module

public import Sorting.Pooling.CConvert

@[expose] public section

/-!
# Tournament cost in the same units as the other transfers
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section


open Pooling (theta Ready)
variable {B L a T : ℝ} {F : ℝ → ℝ} {J : ℕ} {pay : Span → ℝ}
  {Ω I Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop}
  {g : I → Ω → ℝ} {u : Finset I}

def reach (a : ℝ) (J : ℕ) := 8*a*((J:ℝ)+1)

structure Demand (J : ℕ) (pay : Span → ℝ) (L a B : ℝ) (F : ℝ → ℝ) : Prop where
  nn : ∀ s, 0 ≤ pay s
  hit : ∀ x, In01 x → ∀ s : Span, s.lo = 0 → |2*s.hi-L*x| ≤ reach a J →
    F x ≤ pay (s.pad L (floorWidth B))

def ask (pay : Span → ℝ) (L a B : ℝ) (s : Span) :=
  a/unitCost B * pay (s.pad L (floorWidth B))

theorem Demand.support (d : Demand J pay L a B F) (h : Config B L) (hp : 0 < a) :
    Supports J (ask pay L a B) L (a/unitCost B) F := by
  have hq := div_pos hp h.pos
  refine ⟨fun _ => mul_nonneg hq.le (d.nn _),?_⟩
  intro x hx s hs he
  refine mul_le_mul_of_nonneg_left (d.hit _ hx _ hs (he.trans ?_)) hq.le
  have hu : a/unitCost B*L ≤ 2*a := (mul_le_of_le_one_right hq.le h.hi).trans (h.tilt_amount hp)
  unfold reach
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (J:ℝ)+1 by positivity)]

def standard (pay : Span → ℝ) (L a B : ℝ) (s : Span) :=
  s.fee B theta - fee B L - a*pay s

theorem Config.one_item (h : Config B L) (a : ℝ) (pay : Span → ℝ) {s : Span} (hs : s.Within L) :
    standard pay L a B (s.pad L (floorWidth B)) ≤
      unitCost B*(net s L (beta B) (ask pay L a B) - lg L) := by
  have he := congrArg (fun t : ℝ => t * pay (s.pad L (floorWidth B))) (mul_div_cancel₀ a h.pos.ne')
  unfold standard net ask
  linarith only [h.pad_le hs,he]

theorem Config.total (h : Config B L) {s : I → Span} {d : ℕ} {v : ℝ} (hc : u.card = size J)
    (hs : ∀ i ∈ u, (s i).Within L)
    (ht : (1+cutCost B)*(d:ℝ) + ∑ i ∈ u, net (s i) L (beta B) (ask pay L a B) ≤
      gross L (beta B) (cutCost B) (baseTax B) J - a/unitCost B*size J*v) :
    (d:ℝ) + ∑ i ∈ u, standard pay L a B ((s i).pad L (floorWidth B)) ≤
      size J*(fund B - a*v) := by
  have hu := sum_le_sum (s := u) (fun i hi => h.one_item a pay (hs i hi))
  rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at hu
  unfold gross at ht
  have he := mul_le_mul_of_nonneg_left ht h.pos.le
  have h₁ := congrArg (fun t : ℝ => t*(d:ℝ)) h.cut_eq
  have h₂ := congrArg (fun t : ℝ => t*size J*v) (mul_div_cancel₀ a h.pos.ne')
  have h₃ := mul_le_mul_of_nonneg_left h.budget_le (Nat.cast_nonneg (α := ℝ) (size J))
  linarith only [hu,he,h₁,h₂,h₃]

variable [DecidableEq I]
theorem supply (c : Oracle f P g) (hc : u.card = size J)
    (hw : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ g i ω ∧ g i ω ≤ L) (hs : Config B L)
    (hj : 0 < J) (hp : 0 < a) (ht : a*(size J:ℝ) ≤ 1/4) (hd : Demand J pay L a B F)
    (hf : TestFn F T) :
    Game f P (fun ω (z : I → Span) d =>
      (∀ i ∈ u, (z i).Within L ∧ Ready B (z i) ∧ (z i).Has (g i ω)) ∧
      (d:ℝ) + ∑ i ∈ u, standard pay L a B (z i) ≤ size J*(fund B - a*value J F 1)) := by
  have he : a/unitCost B*size J ≤ 1/2 := by
    linarith only [ht,mul_le_mul_of_nonneg_right (hs.tilt_amount hp) (Nat.cast_nonneg (α := ℝ) (size J))]
  have h := targeted c hc hw hs.small hj (div_pos hp hs.pos) he (hd.support hs hp) hf
  apply Game.ret h (fun z _ i => (z i).pad L (floorWidth B))
  intro ω _ z d hz
  exact ⟨fun i hi => hs.padded (hz.1 i hi).1 (hz.1 i hi).2,
    hs.total hc (fun i hi => (hz.1 i hi).1) hz.2⟩

end
end Sorting.Crown
