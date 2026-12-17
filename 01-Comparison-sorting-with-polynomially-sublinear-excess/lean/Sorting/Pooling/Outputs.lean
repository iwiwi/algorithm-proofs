module

public import Sorting.Pooling.Routes

@[expose] public section

/-!
# The mass contributed by one bin of one option
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical

variable {Z h : ℝ}

def depth (p : Start h) := bins p.2.2.1
def endpoint (p : Start h) (j : ℕ) := p.1.x-((j:ℝ)+1/2)*p.2.2.2.x
def Valid (Z : ℝ) (p : Start h) := Usable p.1.x ∧ Admit Z p.1.x p.2
def target (Z : ℝ) (j : ℕ) (s : Bool) (c l : ℝ) :=
  coeff j * field j c * weight s Z l

namespace Setup
variable (s : Setup Z h) {p : Pt h} {i : Choice (width h)}

theorem base_valid (hp : 0 < s.base p) : Usable p.x := by
  unfold base distribute at hp
  obtain ⟨q,hq,he,_⟩ := scatter_pos hp
  exact (show q = p from he) ▸ (s.outer_ok.mp hq)

theorem second_valid {a : Start h} (ha : 0 < s.second a) : Valid Z a := by
  have h₀ : ∃ p, 0 < s.base p * s.follow p a := by
    by_contra! hn
    exact ha.not_ge (sum_nonpos (s := univ) (fun p _ => hn p))
  obtain ⟨p,hp⟩ := h₀
  have hb := pos_of_mul_pos_left hp ((s.follow_cap p).1 a)
  have hh := pos_of_mul_pos_right hp (s.base_cap.1 p)
  have h := s.base_valid hb
  rw [follow,dite_eq_left h,distribute] at hh
  obtain ⟨i,hi,rfl,_⟩ := scatter_pos hh
  exact ⟨h,(s.inner_ok h).mp hi⟩

theorem base_lower (hv : Usable p.x) : 2*p.x*h ≤ s.base p := by
  have hi := s.outer_ok.mpr hv
  rw [base,distribute,scatter_id _ _ hi]
  have hu := request_lb s.outer hi
  change 2*p.x*(p.x+h-p.x)*1/1^2 ≤ _ at hu
  linarith only [hu]

theorem follow_lower (hv : Usable p.x) (ha : Admit Z p.x i) :
    2*left i*((bins i.2.1:ℝ)*width h)*cost Z i/p.x^2 ≤ s.follow p (p,i) := by
  have hi := (s.inner_ok hv).mpr ha
  rw [follow,dite_eq_left hv]
  apply le_trans _ (scatter_lower (s.inner hv).mass_nn (p := Prod.mk p) hi rfl)
  have hh := request_lb (s.inner hv) hi
  change 2*left i*(right i-left i)*cost Z i/p.x^2 ≤ _ at hh
  rwa [show right i-left i = (bins i.2.1:ℝ)*width h by unfold left right;ring] at hh

theorem second_lower (hv : Usable p.x) (ha : Admit Z p.x i) :
    (bins i.2.1:ℝ) * (4*left i*cost Z i*h*width h/p.x) ≤ s.second (p,i) := by
  have he := s.base_lower hv
  have hh := s.follow_lower hv ha
  have hp := hv.pos
  have hw := s.hp
  have hu := mul_le_mul he hh (div_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg (bins_p _).le (i.2.2.nn s.wp)))
    (mul_nonneg (bins_p _).le s.wp.le)) (ha.1.fee s.scale).1) (sq_nonneg _)) (s.base_cap.1 _)
  apply le_trans _ (single_le_sum (s := univ)
    (f := fun q => s.base q * s.follow q (p,i))
    (fun q _ => mul_nonneg (s.base_cap.1 q) ((s.follow_cap q).1 _)) (mem_univ p))
  apply le_trans _ hu
  exact le_of_eq (by field_simp;ring)

def out (s : Setup Z h) (p : Start h) (j : ℕ) : Tile h :=
  (p.2.1,Pt.put s.hp (endpoint p j),p.2.2.2)
def divide (s : Setup Z h) (p : Start h) :=
  scatter (range (depth p)) (s.out p) (fun _ => 1/(depth p:ℝ))

theorem divide_kernel : Kernel s.divide := by
  intro a
  apply scatter_cap _ (fun _ _ => by positivity)
  rw [sum_const,nsmul_eq_mul,card_range,mul_one_div,depth,div_self (bins_p a.2.2.1).ne']

theorem via_bin (hv : Usable p.x) (ha : Admit Z p.x i) {j : ℕ} (hj : j < bins i.2.1)
    {a : Tile h} (he : s.out (p,i) j = a) :
    4 * left i * cost Z i * h * width h/p.x ≤ s.second (p,i)*s.divide (p,i) a := by
  have hu : 1/(bins i.2.1:ℝ) ≤ s.divide (p,i) a :=
    scatter_lower (m := fun _ => 1/(bins i.2.1:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr hj) he
  apply le_trans _ (mul_le_mul (s.second_lower hv ha) hu (by positivity) (s.second_cap.1 (p,i)))
  rw [mul_one_div,mul_div_cancel_left₀ _ (bins_p _).ne']

end Setup

end
end Sorting.Pooling.Fold
