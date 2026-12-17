module

public import Sorting.Pooling.Draw

@[expose] public section

/-!
# Selecting many items in full groups with close actual endpoints
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical

abbrev Bucket (κ : ℝ) := Fin (⌊1/κ⌋₊+1)
def bucket (κ x : ℝ) : Bucket κ :=
  ⟨min ⌊x/κ⌋₊ ⌊1/κ⌋₊,Nat.lt_add_one_of_le (min_le_right _ _)⟩

variable {I A : Type} {κ x y B : ℝ} {u : Finset I}
  {n : ℕ} {i : I} {a : Lot I A}

theorem bucket_near (hk : 0 < κ) (hx : In01 x) (hy : In01 y)
    (he : bucket κ x = bucket κ y) : |x-y| ≤ κ := by
  have hh (z : ℝ) (hz : In01 z) : (bucket κ z).val = ⌊z/κ⌋₊ :=
    min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right hz.2 hk.le))
  have ht : (⌊x/κ⌋₊:ℝ) = ⌊y/κ⌋₊ := congrArg _ ((hh x hx).symm.trans
    ((congrArg Fin.val he).trans (hh y hy)))
  rw [←div_le_one hk,←abs_of_pos hk,←abs_div,sub_div,abs_le]
  constructor <;> linarith only [ht,Nat.floor_le (div_nonneg hx.1 hk.le),
    Nat.floor_le (div_nonneg hy.1 hk.le),Nat.lt_floor_add_one (x/κ),Nat.lt_floor_add_one (y/κ)]

def cluster (a : Lot I A) (κ : ℝ) (i : I) :=
  (a.f i,bucket κ (a.z i).lo,bucket κ (a.z i).hi)

def full (a : Lot I A) (u : Finset I) (κ : ℝ) (n : ℕ) :=
  u.filter fun i => n ≤ (part (cluster a κ) u (cluster a κ i)).card

theorem full_bound [Fintype A] [DecidableEq I] :
    (u.card:ℝ) ≤ (full a u κ n).card + Fintype.card A*(Fintype.card (Bucket κ):ℝ)^2*n := by
  let y := u \ full a u κ n
  have h : (y.card:ℝ) ≤ (univ : Finset (A × Bucket κ × Bucket κ)).card*(n:ℝ) := by
    apply card_cover (w := part (cluster a κ) y)
      (fun i hi => ⟨_,mem_univ _,in_part.mpr ⟨hi,rfl⟩⟩)
    intro p _
    by_cases h₀ : (part (cluster a κ) y p).Nonempty
    · obtain ⟨i,hi⟩ := h₀
      obtain ⟨hy,he⟩ := in_part.mp hi
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hy
      have he' : (part (cluster a κ) u p).card < n :=
        lt_of_not_ge fun hg => hn (mem_filter.mpr ⟨hu,by rwa [he]⟩)
      have ho := tally_le (cluster a κ) (show y ⊆ u from sdiff_subset) p
      exact ho.trans (Nat.cast_le.mpr he'.le)
    · rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,Nat.cast_zero];positivity
  have hc : ((full a u κ n).card:ℝ)+y.card = u.card := by
    rw [←Nat.cast_add,Nat.add_comm]
    exact congrArg _ (card_sdiff_add_card_eq_card (show full a u κ n ⊆ u from filter_subset _ _))
  simp only [card_univ,Fintype.card_prod,Nat.cast_mul] at h
  linarith only [hc,h]

theorem ready_unit {s : Span} (h : Ready B s) : In01 s.lo ∧ In01 s.hi :=
  ⟨⟨h.1,s.lt.le.trans h.2.1⟩,h.1.trans s.lt.le,h.2.1⟩

theorem group_of_full (hi : i ∈ full a u κ n) (hk : 0 < κ)
    (hu : ∀ j ∈ u, Ready B (a.z j)) :
    i ∈ u ∧ ∃ y ⊆ u, y.card = n ∧ ∀ j ∈ y, a.f j = a.f i ∧
      |(a.z j).lo-(a.z i).lo| ≤ κ ∧ |(a.z j).hi-(a.z i).hi| ≤ κ := by
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  obtain ⟨y,hy,hc⟩ := exists_subset_card_eq h
  refine ⟨hi,y,fun j hj => (in_part.mp (hy hj)).1,hc,?_⟩
  intro j hj
  obtain ⟨hj,he⟩ := in_part.mp (hy hj)
  have ht := ready_unit (hu i hi)
  have hv := ready_unit (hu j hj)
  obtain ⟨he,h'⟩ := Prod.mk.inj he
  exact ⟨he,bucket_near hk hv.1 ht.1 (Prod.mk.inj h').1,
    bucket_near hk hv.2 ht.2 (Prod.mk.inj h').2⟩


theorem Lot.allowed {M : ℝ} {p : A → ℝ} (hm : 0 ≤ M) (h : a.counts ≤ M • p)
    (hi : i ∈ a.u) : 0 < p (a.f i) := by
  have he : (part a.f a.u (a.f i)).Nonempty := ⟨i,in_part.mpr ⟨hi,rfl⟩⟩
  have ht : 0 < a.counts (a.f i) := Nat.cast_pos.mpr he.card_pos
  exact pos_of_mul_pos_right (ht.trans_le (h _)) hm

theorem Lot.size_le [Fintype A] {M m : ℝ} {p : A → ℝ} (hm : 0 ≤ M)
    (hp : Capped p m) (h : a.counts ≤ M • p) : (a.u.card:ℝ) ≤ M*m := by
  rw [←tally_sum a.f]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp.2 hm)
  rw [mul_sum]
  exact sum_le_sum (fun i _ => h i)

theorem enlarge {L : ℝ} {s : Span} (hb : 0 ≤ B) (hl : 1/200 ≤ s.len) (hh : s.len ≤ L)
    (hd : L-s.len ≤ 2*κ) : Crown.fee B L - s.fee B theta ≤ 800*κ := by
  have hp := s.pos.trans_le hh
  have hk : 0 ≤ κ := by linarith only [hh,hd]
  have he : (2:ℝ)^0*L ≤ (1+400*κ)*s.len := by
    rw [pow_zero,one_mul]
    linarith only [hd,mul_le_mul_of_nonneg_left hl hk]
  have ha := cost_plus s.pos hp he (by positivity)
  rw [Nat.cast_zero] at ha
  have ht := Real.rpow_le_rpow (one_div_pos.mpr hp).le
    (one_div_le_one_div_of_le s.pos hh) (by unfold theta;positivity : 0 ≤ theta)
  unfold Crown.fee Span.fee Span.price
  linarith only [ha,mul_le_mul_of_nonneg_left ht hb]


end
end Sorting.Pooling
