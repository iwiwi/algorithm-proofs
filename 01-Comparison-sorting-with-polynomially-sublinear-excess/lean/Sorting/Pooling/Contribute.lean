module

public import Sorting.Pooling.Outputs

@[expose] public section

/-!
# Finding the distinct source cells behind a given target cell
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
variable {Z h : ℝ}

def On (Z : ℝ) (u : ℕ) (a : Tile h) := Center u a.2.1.x ∧ Length Z u a.1 a.2.2.x
instance (Z : ℝ) (u : ℕ) (a : Tile h) : Decidable (On Z u a) := by unfold On;infer_instance

def point (a : Tile h) (j : ℕ) := sample a.2.1.x a.2.2.x j
def startBins (a : Tile h) (q : Power) := (range (bins q)).filter fun j =>
  eligible (bins q*a.2.2.x) (point a j)

theorem point_aligned (a : Tile h) (j : ℕ) : Aligned h (point a j) := by
  obtain ⟨k,hk⟩ := a.2.2.aligned
  apply a.2.1.aligned.add
  rw [hk,width]
  refine ⟨(128*(j:ℤ)+64)*k,?_⟩
  push_cast
  ring

theorem point_quota (a : Tile h) (q : Power) :
    quota a.2.1.x a.2.2.x (bins q) =
      ∑ j ∈ startBins a q, (4*(bins q*a.2.2.x)*a.2.2.x/point a j) := by
  rw [startBins,sum_filter]
  rfl

namespace Setup
variable (s : Setup Z h) {a : Tile h} {q : Power} {j : ℕ}

def source (s : Setup Z h) (a : Tile h) (q : Power) (j : ℕ) : Start h :=
  (Pt.put s.hp (point a j),a.1,q,a.2.2)

theorem located (ha : On Z 0 a) (hj : j ∈ startBins a q) :
    (s.source a q j).1.x = point a j ∧ Usable (point a j) := by
  have hp := ha.2.pos s.scale
  have hl : 19/1000 ≤ point a j := ha.1.range.1.trans (sample_lo hp.le _ _)
  have hu : point a j ≤ 495/1000 := (mem_filter.mp hj).2.2
  exact ⟨Pt.put_ok s.hp (by linarith only [hl]) (by linarith only [hu]) (point_aligned a j),
    by constructor <;> linarith only [hl,hu]⟩

theorem source_ok (ha : On Z 0 a) (hq : q ∈ scales a.2.2.x) (hj : j ∈ startBins a q) :
    Valid Z (s.source a q j) ∧ s.out (s.source a q j) j = a := by
  obtain ⟨he,hv⟩ := s.located ha hj
  have ha' : (s.source a q j).2 = (a.1,q,a.2.2) := rfl
  refine ⟨⟨he.symm ▸ hv,ha.2,hq,?_⟩,?_⟩
  · rw [he,ha',right]
    have h₁ := (mem_filter.mp hj).2.1
    have hw := mul_le_mul (bins_le q) s.ws s.wp.le (by positivity)
    dsimp only
    linarith only [hw,h₁]
  · have hc : endpoint (s.source a q j) j = a.2.1.x := by
      rw [endpoint,he,point,sample,ha']
      dsimp only
      ring
    rw [out,hc,ha',Pt.ext s.hp (Pt.put_ok s.hp (a.2.1.nn s.hp) (a.2.1.lt s.hp) a.2.1.aligned)]

theorem source_lower (ha : On Z 0 a) (hq : q ∈ scales a.2.2.x) (hj : j ∈ startBins a q) :
    h*width h*(coeff 0*weight a.1 Z a.2.2.x)*(4*(bins q*a.2.2.x)*a.2.2.x/point a j) ≤
      s.second (s.source a q j) * s.divide (s.source a q j) a := by
  obtain ⟨⟨hv,hi⟩,ht⟩ := s.source_ok ha hq hj
  have he := (s.located ha hj).1
  have hu := s.via_bin hv hi (j := j) (mem_range.mp (mem_filter.mp hj).1) ht
  rw [he,show (s.source a q j).2 = (a.1,q,a.2.2) from rfl] at hu
  apply le_trans _ hu
  simp only [cost,left,frac]
  exact le_of_eq (by ring)

abbrev SourceIdx := Σ _q : Power, ℕ

theorem no_reuse (ha : On Z 0 a) :
    Set.InjOn (fun z : SourceIdx => s.source a z.1 z.2)
      ↑((scales a.2.2.x).sigma (startBins a)) := by
  rintro ⟨q,j⟩ hz ⟨r,k⟩ ht he
  have hr : q = r := congrArg (fun z : Start h => z.2.2.1) he
  subst r
  have h₁ := (s.located ha (j := j) (q := q) (mem_sigma.mp hz).2).1
  have h₂ := (s.located ha (j := k) (q := q) (mem_sigma.mp ht).2).1
  have h₃ : point a j = point a k :=
    h₁.symm.trans ((congrArg (fun z : Start h => z.1.x) he).trans h₂)
  unfold point sample at h₃
  have hj := mul_right_cancel₀ (ha.2.pos s.scale).ne' (add_left_cancel h₃)
  have hk : j = k := Nat.cast_injective (add_right_cancel hj)
  rw [hk]

end Setup

end
end Sorting.Pooling.Fold
