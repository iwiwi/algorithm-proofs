module

public import Sorting.Pooling.Profiles
public import Sorting.Pooling.CenterMass

@[expose] public section

/-!
# Length strips giving matching quantities on the two sides
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


def ratio (s : Bool) (b u : ℝ) := if s then u else Pair.longRatio b u
def strip (Z b : ℝ) (s : Bool) (u : ℝ) := Z*ratio s b u

structure Curve (Z b h δ : ℝ) : Prop extends Setup Z h where
  bp : 0 < b
  bs : b ≤ 1/1000
  dp : 0 < δ
  ds : δ ≤ 1/10^8
  grain : width h ≤ Z*δ/10^4

def domain (δ : ℝ) := Pt.segment δ (571/1000) (969/1000)
def arg {δ : ℝ} (p : Pt δ) := 1+p.x
def lengths (Z b h : ℝ) {δ : ℝ} (s : Bool) (p : Pt δ) :=
  Pt.segment (width h) (strip Z b s (arg p)) (strip Z b s (arg p+δ))

variable {Z b h δ u v : ℝ} {s : Bool} {p q : Pt δ}

namespace Curve
variable (t : Curve Z b h δ)
include t

theorem domain_bounds (hp : p ∈ domain δ) :
    157/100 ≤ arg p ∧ arg p+δ ≤ 197/100 := by
  obtain ⟨hl,hu⟩ := Pt.in_segment.mp hp
  unfold arg
  constructor <;> linarith only [hl,hu,t.ds]

theorem ends (hu : 157/100 ≤ u) (hv : u ≤ 197/100) (s : Bool) :
    Length Z 6 s (strip Z b s u) := by
  have hp := t.scale.pos
  cases s
  · have hh := Pair.target_curve t.scale.pos t.bp t.bs hu hv
    have hl := hh.wmin
    have hd := (Pair.den_range t.bp t.bs hu hv).1
    have hn : 0 < Pair.slopeDen b u := by linarith only [hd]
    have he : Pair.longRatio b u ≤ 139/2 := by
      rw [Pair.longRatio,div_le_iff₀ hn]
      linarith only [hv,hd]
    simp only [strip,ratio,Bool.false_eq_true,ite_false,Length,lower,upper]
    push_cast
    constructor <;> linarith only [hl,hh.dmin,hp,mul_le_mul_of_nonneg_left he hp.le]
  · simp only [strip,ratio,ite_true,Length,lower,upper]
    push_cast
    constructor <;> linarith only [hp,mul_le_mul_of_nonneg_left hu hp.le,
      mul_le_mul_of_nonneg_left hv hp.le]

theorem change (hu : 157/100 ≤ u) (hv : v ≤ 197/100) (he : u ≤ v) (s : Bool) :
    Z*(v-u) ≤ strip Z b s v - strip Z b s u ∧
      strip Z b s v - strip Z b s u ≤ Z*(2600*(v-u)) := by
  rw [strip,strip,←mul_sub]
  have hh := Pair.longRatio_growth t.bp t.bs hu hv he
  constructor <;> apply mul_le_mul_of_nonneg_left _ t.scale.pos.le <;>
    unfold ratio <;> split <;> linarith only [hh.1,hh.2,he]

theorem monotone (hu : 157/100 ≤ u) (hv : v ≤ 197/100) (he : u ≤ v) (s : Bool) :
    strip Z b s u ≤ strip Z b s v :=
  sub_nonneg.mp ((mul_nonneg t.scale.pos.le (sub_nonneg.mpr he)).trans (t.change hu hv he s).1)

theorem positions (hp : p ∈ domain δ) {l : Pt (width h)}
    (hl : l ∈ lengths Z b h s p) :
    Length Z 6 s l.x ∧ |l.x-strip Z b s (arg p)| ≤ Z*(2600*δ) := by
  have hd := t.domain_bounds hp
  have hh := Pt.in_segment.mp hl
  have ha : arg p ≤ arg p+δ := le_add_of_nonneg_right t.dp.le
  refine ⟨⟨(t.ends hd.1 (ha.trans hd.2) s).1.trans hh.1,
    hh.2.le.trans (t.ends (hd.1.trans ha) hd.2 s).2⟩,?_⟩
  have hu := (t.change hd.1 hd.2 ha s).2
  rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
  linarith only [hh.2,hu]

theorem unambiguous (hp : p ∈ domain δ) (hq : q ∈ domain δ) {l : Pt (width h)}
    (hl : l ∈ lengths Z b h s p) (hl' : l ∈ lengths Z b h s q) : p = q := by
  by_contra hne
  have hz (a d : Pt δ) (ha : a ∈ domain δ) (hd : d ∈ domain δ) (he : a.x+δ ≤ d.x)
      (h₁ : l ∈ lengths Z b h s a) (h₂ : l ∈ lengths Z b h s d) : False := by
    have hh := (Pt.in_segment.mp h₁).2
    have hv := (Pt.in_segment.mp h₂).1
    have hw := t.monotone (show 157/100 ≤ arg a+δ by linarith only [(t.domain_bounds ha).1,t.dp])
      (show arg d ≤ 197/100 by linarith only [(t.domain_bounds hd).2,t.dp])
      (by unfold arg;linarith only [he]) s
    exact hh.not_ge (hw.trans hv)
  exact (Pt.distance t.dp hne).elim (fun he => hz p q hp hq he hl hl')
    (fun he => hz q p hq hp he hl' hl)

end Curve

end
end Sorting.Pooling.Fold
