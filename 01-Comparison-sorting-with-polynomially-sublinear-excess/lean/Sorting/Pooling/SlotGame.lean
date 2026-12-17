module

public import Sorting.Pooling.Speeds
public import Sorting.Search

@[expose] public section

/-!
# Searching a pivot while preserving quantitative slot widths
-/

namespace Sorting.High
open Lines
open Finset

noncomputable section


open scoped Classical
variable {Ω Q α : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {X : Ω → ℝ}
  {s : Span} {k r i n K R : ℕ} {A a S g b U : ℝ} {D : ℕ → ℝ}

structure Coarse (R : ℕ) (g b U : ℝ) (u : Finset α) (p : α → ℝ)
    (s : Span) (d : ℕ) : Prop where
  inside : s.Within 1
  low : 4809/10000 ≤ (R:ℝ)*s.len
  high : (R:ℝ)*s.len ≤ 4871/10000
  cost : (d:ℝ)+lg s.len-lg U ≤ -(b*g^2) ∨
    ((d:ℝ)+lg s.len-lg U ≤ 2*(b*g^10) ∧ Near g u p ((R:ℝ)*s.mid))

variable {u : Finset α} {p : α → ℝ} {z : ℕ → ℝ}

theorem slot_search (hr : R = 2^r) (hg : 0 < g) (hb : 0 < b) (hU : 0 < U)
    (hlow : 4809/10000 ≤ short g b U) (hhigh : wide g b U ≤ 4871/10000)
    (hw : Walk g (short g b U) (wide g b U) u p z) (hz : (R:ℝ)*U ≤ z R)
    (cx : Cuts f P X) (hx : ∀ ω, P ω → 0 ≤ X ω ∧ X ω ≤ U) :
    Game f P (fun ω (s : Span) d => s.Has (X ω) ∧ Coarse R g b U u p s d) := by
  have hp : 0 < (R:ℝ) := by rw [hr];positivity
  let e n := z n/R
  let out i : Span := ⟨e i,e (i+1),(div_lt_div_iff_of_pos_right hp).mpr
    (hw.strict (Nat.lt_succ_self i))⟩
  have he (ω) (hω : P ω) : e 0 ≤ X ω ∧ X ω ≤ e (2^r) := by
    unfold e
    rw [hw.start,zero_div,← hr,le_div_iff₀ hp,mul_comm (X ω)]
    exact ⟨(hx ω hω).1,(mul_le_mul_of_nonneg_left (hx ω hω).2 hp.le).trans hz⟩
  apply (cx.locate r _ he).ret (fun i _ => out i)
  intro ω _ i d ho
  obtain ⟨hi,hl,hu,hd⟩ := ho
  subst d
  rw [← hr] at hi
  have hlen : (R:ℝ)*(out i).len = z (i+1)-z i := by
    simp only [out,Span.len,e,← sub_div,mul_div_cancel₀ _ hp.ne']
  have hh : (2:ℝ)^r*(out i).len = z (i+1)-z i := by
    simpa only [hr,Nat.cast_pow,Nat.cast_ofNat] using hlen
  have hw' : 4809/10000 ≤ z (i+1)-z i ∧ z (i+1)-z i ≤ 4871/10000 := by
    rcases hw.width i with h|h
    · exact ⟨hlow.trans h.ge,h.le.trans (hw.inc.trans hhigh)⟩
    · exact ⟨hlow.trans (hw.inc.trans h.1.ge),h.1.le.trans hhigh⟩
  refine ⟨⟨hl,hu⟩,⟨?_,?_⟩,hw'.1.trans hlen.ge,hlen.le.trans hw'.2,?_⟩
  · exact div_nonneg (hw.start.ge.trans (hw.strict.monotone (Nat.zero_le i))) hp.le
  · apply (div_le_one hp).mpr
    have h' := Nat.cast_le (α := ℝ) |>.mpr hi
    linarith only [h',(hw.loc (i+1)).2,hp]
  · rcases hw.width i with h|⟨h,hn⟩
    · left
      apply cost_minus hU (out i).pos _ (by positivity)
      rw [hh,h,short,mul_comm]
    · right
      refine ⟨cost_plus hU (out i).pos ?_ (by positivity),?_⟩
      · rw [hh,h,wide,mul_comm]
      · have hm : (R:ℝ)*(out i).mid = z i + wide g b U/2 := by
          simp only [out,Span.mid,e,mul_div_assoc',mul_add,mul_div_cancel₀ _ hp.ne']
          linarith only [h]
        rw [hm];exact hn


theorem search {H J : ℕ} (h : Lines.Scale H J g) {i : ℕ} (hp : Pivot H i g U) (hr : R = 2^r)
    (hb : 0 < b) (hs : b*g^12 ≤ 1)
    (hw : Walk g (short g b U) (wide g b U) u p z) (hz : (R:ℝ)*U ≤ z R)
    (cx : Cuts f P X) (hx : ∀ ω, P ω → 0 ≤ X ω ∧ X ω ≤ U) :
    Game f P (fun ω (s : Span) d => s.Has (X ω) ∧ Coarse R g b U u p s d) := by
  have hU : 0 < U := by linarith only [hp.lo]
  apply slot_search hr h.pos hb hU _ _ hw hz cx hx
  · unfold short
    linarith only [hp.lo,hp.hi,mul_le_mul_of_nonneg_left
      (scale_bound h.big hb hs (show 2 ≤ 11 by decide)) hU.le]
  · unfold wide
    linarith only [hp.hi,mul_le_mul_of_nonneg_left
      (scale_bound h.big hb hs (show 10 ≤ 11 by decide)) hU.le]

end
end Sorting.High
