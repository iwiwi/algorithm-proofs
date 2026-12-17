module

public import Sorting.Pooling.FinalBins

@[expose] public section

/-!
# Which endpoints have been renewed and when two items fit
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical

def limit {j : ℕ} (γ ρ : ℝ) (u : Word j) (b : Bool) :=
  if ∃ i, u i = b then ρ else γ

def low {h : ℝ} {j : ℕ} (a : Label h j) := lo a.2.2.1.x a.2.2.2.x j
def high {h : ℝ} {j : ℕ} (a : Label h j) := hi a.2.2.1.x a.2.2.2.x j

def Fits (γ ρ : ℝ) {h : ℝ} {j : ℕ} (a : Label h j) (s : Span) :=
  |s.lo-low a| ≤ limit γ ρ a.1 false ∧ |s.hi-high a| ≤ limit γ ρ a.1 true

variable {γ ρ h : ℝ} {j : ℕ} {a : Label h j} {s : Span}
theorem limit_le (hr : ρ ≤ γ) (u : Word j) (b : Bool) : limit γ ρ u b ≤ γ := by
  unfold limit;split <;> first | exact hr | exact le_rfl

theorem renew (γ ρ : ℝ) (u : Word j) (b : Bool) : limit γ ρ (push b u) b = ρ :=
  ite_eq_left ⟨0,push_first _ _⟩

theorem inherit_limit (γ ρ : ℝ) (u : Word j) {b d : Bool} (h : d ≠ b) :
    limit γ ρ (push b u) d = limit γ ρ u d := by
  have he : (∃ i, push b u i = d) ↔ ∃ i, u i = d := by
    constructor
    · rintro ⟨i,hi⟩
      induction i using Fin.cases with
      | zero => exact False.elim (h (hi.symm.trans (push_first _ _)))
      | succ k => exact ⟨k,(push_succ b u k).symm.trans hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.succ,(push_succ b u i).trans hi⟩
  unfold limit
  simp only [he]

theorem Fits.approx (hf : Fits γ ρ a s) (hr : ρ ≤ γ) :
    |s.lo-low a| ≤ γ ∧ |s.hi-high a| ≤ γ :=
  ⟨hf.1.trans (limit_le hr _ _),hf.2.trans (limit_le hr _ _)⟩

theorem estimates {η : ℝ} (h₁ : |s.lo-low a| ≤ η) (h₂ : |s.hi-high a| ≤ η) :
    |s.mid-a.2.2.1.x| ≤ η ∧ |s.len-span a.2.2.2.x j| ≤ 2*η := by
  unfold Span.mid Span.len
  unfold low lo at h₁
  unfold high hi at h₂
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  obtain ⟨ht,hv⟩ := abs_le.mp h₂
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

variable {L B T δ : ℝ} {x y : Label h 6} {z : Span} {v : Link h δ}

structure Pairing (L B T h δ ρ : ℝ) : Prop extends Curve (64*T) (Pair.tilt B) h δ where
  src : Base L B T
  close : 2*ρ + 2600*T*δ ≤ Pair.tilt B*T/1000000

namespace Pairing
variable (t : Pairing L B T h δ ρ)
include t

theorem tp : 0 < T := lt_of_lt_of_le (by norm_num) t.src.lo

theorem aligned {b : Bool} (hp : Present (64*T) (Pair.tilt B) δ x)
    (he : t.toCurve.assign x = (b,v)) (hf : Fits γ ρ x s) :
    v.2.2 ∈ domain δ ∧ |s.mid-v.2.1.x| ≤ ρ ∧
    |s.len-T*ratio b (Pair.tilt B) (arg v.2.2)| ≤ Pair.tilt B*T/1000000 := by
  obtain ⟨hv,hl⟩ := t.toCurve.which_ok hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨h₁,h₂⟩ := hf
  rw [limit,ite_eq_left (both hp.1 false)] at h₁
  rw [limit,ite_eq_left (both hp.1 true)] at h₂
  obtain ⟨hm,hs⟩ := estimates (a := x) h₁ h₂
  refine ⟨hv,hm,?_⟩
  have ha := (t.toCurve.positions hv hl).2
  unfold strip at ha
  rw [span] at hs
  obtain ⟨h₃,h₄⟩ := abs_le.mp hs
  obtain ⟨h₅,h₆⟩ := abs_le.mp ha
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄,h₅,h₆,t.close]

theorem good (hp : Present (64*T) (Pair.tilt B) δ x) (hq : Present (64*T) (Pair.tilt B) δ y)
    (hx : t.toCurve.assign x = (true,v)) (hy : t.toCurve.assign y = (false,v))
    (hs : Fits γ ρ x s) (hz : Fits γ ρ y z) :
    Pair.Good (s.dilate t.src.lp) (z.dilate t.src.lp) L B theta := by
  obtain ⟨hv,h₁,h₃⟩ := t.aligned hp hx hs
  obtain ⟨_,h₂,h₄⟩ := t.aligned hq hy hz
  have he := t.toCurve.domain_bounds hv
  have ht := Pair.target_curve t.tp t.bp t.bs he.1
    (show arg v.2.2 ≤ 197/100 by linarith only [he.2,t.dp])
  have hm : |s.mid-z.mid| ≤ Pair.tilt B*T/1000000 := by
    apply (abs_sub_le _ v.2.1.x _).trans
    rw [abs_sub_comm _ z.mid]
    linarith only [h₁,h₂,t.close,mul_pos t.tp t.dp]
  exact Pair.edge t.src (by decide : 0 ≤ 2) (by simp) (ht.both h₃ h₄ hm).1 (ht.both h₃ h₄ hm).2

end Pairing

end
end Sorting.Pooling.Fold
