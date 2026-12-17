module

public import Sorting.Pooling.Area

@[expose] public section

/-!
# A common finite population of two lengths at the same center
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical

def mixed : Finset (Word 6) := univ \ {fun _ => true,fun _ => false}
theorem both {u : Word 6} (hu : u ∈ mixed) (b : Bool) : ∃ i, u i = b := by
  have hh := (mem_sdiff.mp hu).2
  by_contra! hn
  have he : u = fun _ => !b := funext (fun i => by specialize hn i;cases b <;> simp_all)
  apply hh
  rw [he]
  cases b <;> simp

theorem mixed_count : mixed.card = 62 := by
  have he : (fun _ : Fin 6 => true) ≠ fun _ => false :=
    fun h => Bool.noConfusion (congrFun h 0)
  rw [mixed,card_sdiff_of_subset (subset_univ _),card_univ,word_count,card_pair he]
  norm_num

abbrev Link (h δ : ℝ) := Word 6 × Pt h × Pt δ
def links (h δ : ℝ) : Finset (Link h δ) := mixed ×ˢ core h ×ˢ domain δ

variable {h δ : ℝ}

def portion (p : Pt δ) := δ/(arg p+δ)
def share (v : Link h δ) :=
  prob^6*(68/100)*(99/100)*(h*field 6 v.2.1.x)*portion v.2.2

def demand (h δ : ℝ) (a : Bool × Link h δ) :=
  if a.2 ∈ links h δ then share a.2 else 0

theorem portion_low (hd : 0 < δ) (hs : δ ≤ 1/10^8) :
    222/1000 ≤ ∑ p ∈ domain δ, portion p := by
  let f (x : ℝ) := 1/(1+x+δ)
  have he (x : ℝ) (hl : 571/1000 ≤ x) (_hu : x < 969/1000) :
      (-10000/31329)*x + (25400-10000*δ)/31329 ≤ f x := by
    have hp : 0 < 1+x+δ := by linarith
    rw [show f x = 1/(1+x+δ) from rfl,le_div_iff₀ hp]
    linarith only [sq_nonneg (1+x+δ-177/100)]
  have hu := Pt.affine hd (by norm_num) (by norm_num) (by norm_num) f _ _
    (by norm_num : (0:ℝ) ≤ 56/100) he (by intros;linarith)
  have ht (p : Pt δ) : δ*f p.x = portion p := by
    rw [portion,arg,show f p.x = 1/(1+p.x+δ) from rfl,mul_one_div]
  unfold domain
  simp_rw [ht] at hu
  linarith only [hu,hs]

theorem share_sum (h δ : ℝ) :
    (∑ v ∈ links h δ, share v) =
      (mixed.card:ℝ) * (prob^6*(68/100)*(99/100)*(∑ p ∈ core h, h*field 6 p.x)*
        ∑ p ∈ domain δ, portion p) := by
  rw [links,sum_product]
  simp only [share,sum_product,←mul_sum,←sum_mul,sum_const,nsmul_eq_mul]
  ring

namespace Curve
variable {Z b : ℝ} (t : Curve Z b h δ)
include t

theorem demand_nn (a : Bool × Link h δ) : 0 ≤ demand h δ a := by
  rw [demand]
  split
  next hv =>
    obtain ⟨_,hc,hp⟩ := (show a.2.1 ∈ mixed ∧ a.2.2.1 ∈ core h ∧ a.2.2.2 ∈ domain δ by
      simpa only [links,mem_product] using hv)
    have h₁ := (core_valid hc).unit.1
    have h₂ : 0 < arg a.2.2.2 := by linarith only [(t.domain_bounds hp).1]
    have := t.dp
    have := t.hp
    have := prob_pos
    unfold share portion
    positivity
  next => exact le_rfl

theorem matched : 7/1000 ≤ Pair.overlap (demand h δ) := by
  have he : Pair.overlap (demand h δ) = ∑ v ∈ links h δ, share v := by
    simp only [Pair.overlap,demand,min_self,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he,share_sum,mixed_count]
  have hc := center_mass t.hp (t.tiny.trans (by norm_num))
  have hp := portion_low t.dp t.ds
  rw [prob,Nat.cast_ofNat]
  have hs := mul_le_mul hc hp (by norm_num) (le_trans (by norm_num) hc)
  linarith only [hs]

end Curve

end
end Sorting.Pooling.Fold
