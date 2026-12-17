module

public import Sorting.Layout

@[expose] public section

/-!
# Counting endpoint requests along and across the length parameter

A key has two natural indices. At fixed length the midpoints are equally
spaced. After choosing an upper slot the admissible lower endpoints can
also be counted using the monotone increase in length.
-/

namespace Sorting.Layout
noncomputable section
open Finset
open scoped Classical

variable {h : Layout} {u s : Finset Key} {a : Bool} {x y : Key} {d : ℝ}

theorem pbig (h : Layout) : 1000000 ≤ (h.P:ℝ) := by
  have := h.large
  unfold P
  exact_mod_cast (show 1000000 ≤ 128*h.R by omega)

theorem pop (ha : h.Active u) : (h.Q:ℝ)^2 ≤ 10*u.card := by
  have hi := ha.2
  rw [h.key_count] at hi
  exact_mod_cast hi

theorem range_count {α : Type} {t : Finset α} {f : α → ℕ} {p d : ℝ}
    (hp : 0 < p) (hd : 0 ≤ d)
    (h : ∀ i ∈ t, ∀ j ∈ t, p*((f i:ℝ)-f j) ≤ d) :
    p*((t.image f).card:ℝ) ≤ d+p := by
  by_cases he : t.Nonempty
  · obtain ⟨k,hk,hm⟩ := t.exists_min_image f he
    have hh : (↑(t.image f).card:ℝ) ≤ ((f k:ℝ)+d/p)-(f k:ℝ)+1 := by
      apply count_naturals (le_add_of_nonneg_right (div_nonneg hd hp.le))
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      refine ⟨Nat.cast_le.mpr (hm j hj),?_⟩
      rw [← sub_le_iff_le_add',le_div_iff₀ hp,mul_comm]
      exact h j hj k hk
    rw [add_sub_cancel_left] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,mul_div_cancel₀ d hp.ne']
  · rw [not_nonempty_iff_eq_empty.mp he,image_empty,card_empty,Nat.cast_zero,mul_zero]
    exact add_nonneg hd hp.le

theorem line_mass (h : Layout) (hd : 0 ≤ d) {k : ℕ}
    (hs : ∀ i ∈ s, i.2 = k)
    (hx : ∀ i ∈ s, ∀ j ∈ s, (h.P:ℝ)*(h.mid i-h.mid j) ≤ d) :
    (h.P:ℝ)*s.card ≤ (100*d+1)*h.Q := by
  have hq : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  have hp : 0 < (h.P:ℝ) := Nat.cast_pos.mpr h.pp
  have hi : Set.InjOn Prod.fst (s : Set Key) :=
    fun i hi j hj he => Prod.ext he ((hs i hi).trans (hs j hj).symm)
  have hm (i) (h₁ : i ∈ s) (j) (h₂ : j ∈ s) :
      (h.P:ℝ)*((i.1:ℝ)-j.1) ≤ 100*d*h.Q := by
    have hh := hx i h₁ j h₂
    rw [mid,mid,add_sub_add_left_eq_sub,← sub_div,← mul_div_assoc,
      div_le_iff₀ (by positivity)] at hh
    linarith only [hh]
  have hh := range_count (f := Prod.fst) hp (by positivity) hm
  rw [card_image_of_injOn hi] at hh
  linarith only [hh,h.psub]

theorem len_equal (h : Layout) (a : Bool) (hxy : x.2 = y.2) : h.len a x = h.len a y := by
  unfold len param
  rw [hxy]

theorem index_inc (a : Bool) (hx : x ∈ h.keys) (hy : y ∈ h.keys)
    (he : y.2 ≤ x.2) : (x.2:ℝ)-y.2 ≤ 42000*h.Q*(h.len a x-h.len a y) := by
  have hq : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  have h₁ : h.param y ≤ h.param x := by
    rw [param,param]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by positivity))
  have h₂ : h.param x-h.param y ≤ 2100*(h.len a x-h.len a y) := by
    have h₃ : h.param x-h.param y ≤ 2100*(h.T*(h.param x-h.param y)) := by
      linarith only [mul_le_mul_of_nonneg_right h.low (sub_nonneg.mpr h₁)]
    have hm := (Match.longRatio_growth h.bp h.small (h.param_range hy).1 (h.param_range hx).2 h₁).1
    cases a
    · simp only [len,Bool.false_eq_true,ite_false]
      linarith only [h₃,mul_le_mul_of_nonneg_left hm h.tp.le, h₁]
    · simp only [len,ite_true]
      linarith only [h₃]
  rw [param,param,add_sub_add_left_eq_sub,← sub_div,div_le_iff₀ (by positivity)] at h₂
  linarith only [h₂]

theorem vertical (h : Layout) (a : Bool) (s : Finset Key)
    (hu : s ⊆ h.keys) (hh : ∀ i ∈ s, ∀ j ∈ s, (h.P:ℝ)*(h.V a i - h.V a j) ≤ 1/5) :
    (h.P:ℝ)*s.card ≤ 21*(h.Q:ℝ)^2 := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr h.pp
  have hv (k : ℕ) (_ : k ∈ range h.Q) :
      ((s.filter fun i => i.2 = k).card:ℝ) ≤ 21*(h.Q:ℝ)/h.P := by
    rw [le_div_iff₀ hp,mul_comm]
    have ht : (100*(1/5:ℝ)+1) = 21 := by norm_num
    rw [← ht]
    apply h.line_mass (by norm_num) (k := k) (fun _ hi => (mem_filter.mp hi).2)
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hv := hh i hi j hj
    rw [V,V,h.len_equal a (hi'.trans hj'.symm),add_sub_add_right_eq_sub] at hv
    exact hv
  have hz := count_fibers (s := s) (t := range h.Q) (f := Prod.snd)
    (fun _ hi => (mem_product.mp (hu hi)).2) hv
  rw [card_range,← mul_div_assoc,le_div_iff₀ hp] at hz
  linarith only [hz]

theorem narrow (h : Layout) (a : Bool) (s : Finset Key) (hu : s ⊆ h.keys)
    (hv : ∀ i ∈ s, ∀ j ∈ s, (h.P:ℝ)*(h.V a i-h.V a j) ≤ 1)
    (hw : ∀ i ∈ s, ∀ j ∈ s, (h.P:ℝ)*(h.U a i-h.U a j) ≤ 1/20) :
    (h.P:ℝ)^2*s.card ≤ 72000*(h.Q:ℝ)^2 := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr h.pp
  have hq := Nat.cast_pos (α := ℝ) |>.mpr h.qp
  have hh (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      (h.P:ℝ)*((i.2:ℝ)-j.2) ≤ 11025*h.Q := by
    rcases le_total j.2 i.2 with he|he
    · have hl := hv i hi j hj
      have hr := hw j hj i hi
      have hx : (h.P:ℝ)*(h.len a i - h.len a j) ≤ 21/80 := by
        linarith only [hl,hr,congrArg (fun t => (h.P:ℝ)*t) (h.VU a i),
          congrArg (fun t => (h.P:ℝ)*t) (h.VU a j)]
      linarith only [mul_le_mul_of_nonneg_left (index_inc a (hu hi) (hu hj) he) hp.le,
        mul_le_mul_of_nonneg_right hx hq.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos hp.le
        (sub_nonpos.mpr (Nat.cast_le.mpr he))).trans (by positivity)
  have hk := range_count (f := Prod.snd) hp (by positivity) hh
  have hk' : (h.P:ℝ)*(s.image Prod.snd).card ≤ 12000*h.Q :=
    hk.trans (by linarith only [h.psub,hq])
  have hl (k : ℕ) (_ : k ∈ s.image Prod.snd) :
      ((s.filter fun i => i.2 = k).card:ℝ) ≤ 6*(h.Q:ℝ)/h.P := by
    rw [le_div_iff₀ hp,mul_comm]
    have ht : (100*(1/20:ℝ)+1) = 6 := by norm_num
    rw [← ht]
    apply h.line_mass (by norm_num) (k := k) (fun _ hi => (mem_filter.mp hi).2)
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hh' := hw i hi j hj
    rw [U,U,h.len_equal a (hi'.trans hj'.symm),sub_sub_sub_cancel_right] at hh'
    exact hh'
  have ht := count_fibers (s := s) (f := Prod.snd) (fun _ hi => mem_image_of_mem _ hi) hl
  rw [← mul_div_assoc,le_div_iff₀ hp] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hp.le,mul_le_mul_of_nonneg_right hk' hq.le]

theorem front_group (h : Layout) (ha : h.Active u) (a : Bool) :
    ∃ t ⊆ u, Spaced t (h.V a) (1/(10*h.P)) ∧ (h.P:ℝ) ≤ 210*t.card := by
  have hp : 0 < (h.P:ℝ) := Nat.cast_pos.mpr h.pp
  have hq : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  let r : ℝ := 1/(10*h.P)
  obtain ⟨t,ht,hs,he⟩ := select_spaced u (h.V a) (show 0 < r by unfold r;positivity)
  let S i := u.filter (fun j => |h.V a j-h.V a i| < r)
  have hi (k) (_ : k ∈ t) : ((S k).card:ℝ) ≤ 21*(h.Q:ℝ)^2/h.P := by
    rw [le_div_iff₀ hp,mul_comm]
    apply h.vertical a _ ((filter_subset _ _).trans ha.1)
    intro i hi j hj
    have hx := (abs_lt.mp (mem_filter.mp hi).2).2
    have hy := (abs_lt.mp (mem_filter.mp hj).2).1
    have hh : h.V a i - h.V a j ≤ 1/(10*h.P) + 1/(10*h.P) := by
      change _ ≤ r+r;linarith only [hx,hy]
    rw [← add_div,le_div_iff₀ (by positivity)] at hh
    linarith only [hh]
  refine ⟨t,ht,hs,?_⟩
  have hn := card_cover (s := u) (t := t) (w := S) (fun i hi => by
    obtain ⟨j,hj,hh⟩ := he i hi
    exact ⟨j,hj,mem_filter.mpr ⟨hi,hh⟩⟩) hi
  rw [← mul_div_assoc,le_div_iff₀ hp] at hn
  apply (mul_le_mul_iff_of_pos_left (pow_pos hq 2)).mp
  linarith only [hn,mul_le_mul_of_nonneg_right (pop ha) hp.le]

theorem back_slot (h : Layout) (ha : h.Active u) (a : Bool) :
    ∃ x ∈ u, ∃ s ⊆ u, 5*(h.Q:ℝ)^2 ≤ h.P*s.card ∧
      ∀ i ∈ s, tile h.P (h.V a i) = tile h.P (h.V a x) := by
  let T := projection u (h.V a) h.P
  let S k := u.filter fun i => tile h.P (h.V a i) = k
  have ht : (T.card:ℝ) ≤ (h.P:ℝ)/50 := by
    let v : ℝ := if h.direct then (if a then 1/5 + 2*(7*h.T/4) else 1/5+2*(6*h.T))
      else (if a then 1/5 + 5*(7*h.T/4)/2 else 1/5 + 5*(6*h.T)/2)
    have hh := projection_bound (show v ≤ v+7/400 by linarith) h.P
      (s := u) (f := h.V a) (by
        intro i hi
        have hx := ha.1 hi
        refine ⟨le_trans (by norm_num) (h.peak a hx).1,?_⟩
        obtain ⟨hl,hu⟩ := h.mid_range hx
        have ht := h.curve hx
        unfold V v
        cases hd : h.direct <;> cases a <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
          constructor <;> linarith only [ht.dmin,ht.dmax,ht.wmin,ht.wmax,h.high,hl,hu])
    linarith only [hh,h.pbig]
  have hx : T.Nonempty := by
    have hq := Nat.cast_pos (α := ℝ) |>.mpr h.qp
    have hu : 0 < (u.card:ℝ) := by linarith only [pop ha,sq_pos_of_pos hq]
    exact (card_pos.mp (Nat.cast_pos.mp hu)).image _
  obtain ⟨k,hk,hv⟩ := T.exists_max_image (fun k => (S k).card) hx
  have hh : (u.card:ℝ) ≤ T.card*(S k).card := by
    apply count_fibers (s := u) (t := T) (f := fun i => tile h.P (h.V a i)) (fun _ hi => mem_image_of_mem (fun z => tile h.P (h.V a z)) hi)
    exact fun i hi => Nat.cast_le.mpr (hv i hi)
  obtain ⟨x,hx,he⟩ := mem_image.mp hk
  refine ⟨x,hx,S k,filter_subset _ _,?_,fun _ hi => ((mem_filter.mp hi).2).trans he.symm⟩
  linarith only [pop ha,hh,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (S k).card)]

theorem back_group (h : Layout) (ha : h.Active u) (a : Bool) :
    ∃ x ∈ u, ∃ t ⊆ u, Spaced t (h.U a) (1/(40*h.P)) ∧ (h.P:ℝ) ≤ 15000*t.card ∧
      ∀ i ∈ t, tile h.P (h.V a i) = tile h.P (h.V a x) := by
  have hp : 0 < (h.P:ℝ) := Nat.cast_pos.mpr h.pp
  have hq : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  obtain ⟨x,hx,s,hs,hm,hv⟩ := h.back_slot ha a
  let r : ℝ := 1/(40*h.P)
  obtain ⟨t,ht,ht',he⟩ := select_spaced s (h.U a) (show 0 < r by unfold r;positivity)
  let S i := s.filter fun j => |h.U a j-h.U a i| < r
  have hi (k) (_ : k ∈ t) : ((S k).card:ℝ) ≤ 72000*(h.Q:ℝ)^2/(h.P:ℝ)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hp),mul_comm]
    apply h.narrow a _ ((filter_subset _ _).trans (hs.trans ha.1))
    · intro i hi j hj
      have ha' (i) (hi : i ∈ S k) := (mem_filter.mp hi).1
      have hz (i) (hi : i ∈ S k) : 0 ≤ h.V a i :=
        le_trans (by norm_num) (h.peak a (ha.1 (hs (ha' i hi)))).1
      have hh := (abs_le.mp (tile_close h.pp (hz i hi) (hz j hj)
        ((hv _ (ha' i hi)).trans (hv _ (ha' j hj)).symm))).2
      rw [le_div_iff₀ hp] at hh
      rw [mul_comm]
      exact hh
    · intro i hi j hj
      have hx' := (abs_lt.mp (mem_filter.mp hi).2).2
      have hy := (abs_lt.mp (mem_filter.mp hj).2).1
      have hh : h.U a i - h.U a j ≤ 1/(40*h.P) + 1/(40*h.P) := by
        change _ ≤ r+r;linarith only [hx',hy]
      rw [← add_div,le_div_iff₀ (by positivity)] at hh
      linarith only [hh]
  refine ⟨x,hx,t,ht.trans hs,ht',?_,fun _ hj => hv _ (ht hj)⟩
  have hn := card_cover (s := s) (t := t) (w := S) (fun i hi => by
    obtain ⟨j,hj,hh⟩ := he i hi
    exact ⟨j,hj,mem_filter.mpr ⟨hi,hh⟩⟩) hi
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hp)] at hn
  apply (mul_le_mul_iff_of_pos_left (pow_pos hq 2)).mp
  linarith only [hn,mul_le_mul_of_nonneg_right hm hp.le,
    show 0 ≤ (t.card:ℝ)*(h.Q:ℝ)^2 by positivity]

end
end Sorting.Layout
