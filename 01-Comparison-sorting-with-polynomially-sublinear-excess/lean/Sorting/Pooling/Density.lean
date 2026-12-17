module

public import Sorting.Pooling.Stock
public import Sorting.Mesh

@[expose] public section

/-!
# A uniform bound on the mass of requests in a midpoint range
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
variable {Z h M c d : ℝ} {j : ℕ} {I : Type} {s : Setup Z h}
  {u : Finset I} {x : Lot I (Label h j)}

def centers (h c d : ℝ) := univ.filter fun p : Pt h => c-d ≤ p.x ∧ p.x ≤ c+d
def localTags (h c d : ℝ) (j : ℕ) : Finset (Label h j) :=
  univ ×ˢ (univ ×ˢ (centers h c d ×ˢ univ))

theorem word_bound (hj : j ≤ 6) : (Fintype.card (Word j):ℝ) ≤ 64 := by
  rw [word_count]
  exact_mod_cast (show 2^j ≤ 64 from Nat.pow_le_pow_right (by decide) hj)

theorem tag_bound (s : Setup Z h) (hj : j ≤ 6) (hd : h ≤ d) (c : ℝ) :
    (localTags h c d j).card*(h*width h) ≤ 1000*d := by
  have hp := s.hp
  have hv := hp.trans_le hd
  have ha : (centers h c d).card*h ≤ 3*d :=
    (Pt.count_above s.hp (c-d) (c+d) (by linarith only [hv])).trans (by linarith only [hd])
  have hw := s.wp
  have hb := Pt.size s.wp (by linarith only [s.ws])
  have ht := mul_le_mul ha hb (by positivity) (by positivity)
  have hu := mul_le_mul (word_bound hj) ht (by positivity) (by norm_num)
  rw [localTags,card_product,card_product,card_product,card_univ,card_univ,card_univ,
    Fintype.card_bool]
  push_cast
  linarith only [hu,hv]

theorem local_cap [DecidableEq I] (s : Setup Z h) (hj : j ≤ 6) (hd : h ≤ d) (hm : 0 ≤ M)
    (hx : x.counts ≤ M • quotaAt Z j) (hu : u ⊆ x.u)
    (hl : ∀ i ∈ u, |(x.f i).2.2.1.x-c| ≤ d) : (u.card:ℝ) ≤ 10^14*M*d := by
  have ht (a : Label h j) : x.counts a ≤ M*(h*width h*10^11) :=
    (hx a).trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (s.goal_nn hj a.2) (pow_le_one₀ prob_pos.le prob_le)).trans
        (s.goal_small hj a.2)) hm)
  have hh (i) (hi : i ∈ u) : x.f i ∈ localTags h c d j := by
    have he := abs_le.mp (hl i hi)
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by constructor <;> linarith only [he.1,he.2]⟩,mem_univ _⟩⟩⟩
  apply le_trans (card_cover (w := part x.f x.u)
    (fun i hi => ⟨_,hh i hi,in_part.mpr ⟨hu hi,rfl⟩⟩) (fun a _ => ht a))
  linarith only [mul_le_mul_of_nonneg_left (tag_bound s hj hd c) hm]


theorem dense [DecidableEq I] (s : Setup Z h) (hj : j ≤ 6) (hm : 0 < M)
    (hx : x.counts ≤ M • quotaAt Z j) (hu : u ⊆ x.u) (hc : M ≤ 10^10*(u.card:ℝ))
    {R : ℕ} {G : ℝ} (hG : 10^30 ≤ G) (hr : 1000*G^6 ≤ R)
    (hs : h ≤ 1/(R:ℝ)) (f : I → ℝ)
    (hf : ∀ i ∈ u, |f i-(x.f i).2.2.1.x| ≤ 1/(R:ℝ)) :
    ∃ t ⊆ u, High.Dense R G t (fun i => (R:ℝ)*f i) := by
  have hg : 0 < G := by linarith only [hG]
  have h₁ : 1 ≤ G^2 := one_le_pow₀ (by linarith only [hG])
  have h₂ : 10^6 ≤ (R:ℝ) := by
    linarith only [hr,pow_le_pow_right₀ (by linarith only [hG] : 1 ≤ G) (show 1 ≤ 6 by decide),hG]
  have hp : 0 < (R:ℝ) := by linarith only [h₂]
  let q (i : I) := (R:ℝ)*f i
  obtain ⟨t,ht,hsep,hcover⟩ := select_spaced u q (sq_pos_of_pos hg)
  refine ⟨t,ht,hr,?_,hsep,?_⟩
  · let d := 2*G^2/(R:ℝ)
    have hd : h ≤ d := hs.trans (div_le_div_of_nonneg_right (by linarith only [h₁]) hp.le)
    let v (i : I) := u.filter fun k => |q k-q i| < G^2
    have he (i) (_ : i ∈ t) : ((v i).card:ℝ) ≤ 10^14*M*d := by
      apply local_cap s hj hd hm.le hx ((filter_subset _ _).trans hu) (c := f i)
      intro k hk
      obtain ⟨hk,ha⟩ := mem_filter.mp hk
      apply (abs_sub_le _ (f k) _).trans
      rw [abs_sub_comm]
      have hb : |f k-f i| ≤ G^2/(R:ℝ) := by
        rw [le_div_iff₀ hp,mul_comm,←abs_of_pos hp,←abs_mul,mul_sub]
        exact ha.le
      apply (add_le_add (hf k hk) hb).trans
      rw [←add_div]
      exact div_le_div_of_nonneg_right (by linarith only [h₁]) hp.le
    have hh := card_cover (w := v) (fun k hk => by
      obtain ⟨i,hi,he'⟩ := hcover k hk
      exact ⟨i,hi,mem_filter.mpr ⟨hk,he'⟩⟩) he
    have hh' := mul_le_mul_of_nonneg_right hh hp.le
    have hd' : d*(R:ℝ) = 2*G^2 := div_mul_cancel₀ _ hp.ne'
    apply (mul_le_mul_iff_of_pos_left hm).mp
    linarith only [hh',mul_le_mul_of_nonneg_right hc hp.le,
      congrArg (fun z : ℝ => z*M*t.card) hd',
      mul_le_mul_of_nonneg_left (by linarith only [hG] : 2*10^26 ≤ G) (show 0 ≤ G^2*M*t.card by positivity)]
  · intro i hi
    have he := Setup.quota_valid (Lot.allowed hm.le hx (hu (ht hi)))
    have hl := he.1.range
    have ha : 1/(R:ℝ) ≤ 1/10^6 := one_div_le_one_div_of_le (by norm_num) h₂
    have hb := abs_le.mp ((hf i (ht hi)).trans ha)
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl.1 hp.le,
      mul_le_mul_of_nonneg_left hb.1 hp.le,hp],
      by linarith only [mul_le_mul_of_nonneg_left hl.2 hp.le,
        mul_le_mul_of_nonneg_left hb.2 hp.le,hp]⟩


end
end Sorting.Pooling.Fold
