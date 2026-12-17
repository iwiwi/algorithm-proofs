module

public import Sorting.Pooling.Shape

@[expose] public section

/-!
# A finite sum giving more than 0.055 common center mass
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
variable {h : ℝ}

def core (h : ℝ) :=
  Pt.segment h (2/100) (247/1000) ∪ Pt.segment h (248/1000) (47/100)

theorem core_valid {p : Pt h} (hp : p ∈ core h) : Center 6 p.x := by
  simp only [core,mem_union,Pt.in_segment] at hp
  unfold Center shrink top
  push_cast
  rcases hp with ⟨hl,hu⟩|⟨hl,hu⟩
  · exact ⟨by linarith,by linarith,Or.inl (by linarith)⟩
  · exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩

set_option maxHeartbeats 600000 in
theorem center_mass (hh : 0 < h) (hs : h ≤ 1/10^8) :
    55/1000 ≤ ∑ p ∈ core h, h*field 6 p.x := by
  have h0 := Pt.affine (a := 2/100) (b := 247/1000) (v := 116/1000) hh
    (by norm_num) (by norm_num) (by norm_num) (field 6) (7/8) (-7/10^5)
    (by norm_num) (by
      intro x hl hu
      unfold field shape shrink top
      push_cast
      rw [ite_eq_left (by linarith : x ≤ 495/1000/2)]
      linarith) (by intros;linarith)
  have h1 := Pt.affine (a := 248/1000) (b := 37125/10^5) (v := 154/1000) hh
    (by norm_num) (by norm_num) (by norm_num) (field 6) 0 (1546175/10^7)
    (by norm_num) (by
      intro x hl hu
      unfold field shape shrink top
      push_cast
      rw [ite_eq_right (by linarith : ¬x ≤ 495/1000/2)]
      unfold tail top
      rw [min_eq_left (by linarith : 495/1000/4 ≤ 495/1000-x),
        min_eq_left (by linarith : 495/1000/8 ≤ 495/1000-x)]
      linarith) (by intros;linarith)
  have h2 := Pt.affine (a := 37125/10^5) (b := 433125/10^6) (v := 123/1000) hh
    (by norm_num) (by norm_num) (by norm_num) (field 6) (-1) (5258675/10^7)
    (by norm_num) (by
      intro x hl hu
      unfold field shape shrink top
      push_cast
      rw [ite_eq_right (by linarith : ¬x ≤ 495/1000/2)]
      unfold tail top
      rw [min_eq_right (by linarith : 495/1000-x ≤ 495/1000/4),
        min_eq_left (by linarith : 495/1000/8 ≤ 495/1000-x)]
      linarith) (by intros;linarith)
  have h3 := Pt.affine (a := 433125/10^6) (b := 47/100) (v := 65/1000) hh
    (by norm_num) (by norm_num) (by norm_num) (field 6) (-3/2) (74243/10^5)
    (by norm_num) (by
      intro x hl hu
      unfold field shape shrink top
      push_cast
      rw [ite_eq_right (by linarith : ¬x ≤ 495/1000/2)]
      unfold tail top
      rw [min_eq_right (by linarith : 495/1000-x ≤ 495/1000/4),
        min_eq_right (by linarith : 495/1000-x ≤ 495/1000/8)]
      linarith) (by intros;linarith)
  rw [core,sum_union (Pt.sep (by norm_num) h),
    Pt.split_sum (a := 248/1000) (b := 37125/10^5) (by norm_num) (by norm_num),
    Pt.split_sum (a := 37125/10^5) (b := 433125/10^6) (by norm_num) (by norm_num)]
  linarith only [h0,h1,h2,h3,hs]

end
end Sorting.Pooling.Fold
