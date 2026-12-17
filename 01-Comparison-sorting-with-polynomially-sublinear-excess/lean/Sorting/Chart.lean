module

public import Sorting.Mesh

@[expose] public section

/-!
# A counting lemma for the four stages of preparation

Cut one coordinate into m intervals and the other into p. Many points
lie in rectangles whose projection onto the first coordinate occupies
a positive fraction of its fine cells. The grid can have a different
upper bound K on multiplicity for each of the two lengths.
-/

namespace Sorting
noncomputable section
open Finset
open scoped Classical

variable {α : Type}

structure Chart (u : Finset α) (f w : α → ℝ) (L : ℕ) (K : ℝ) : Prop where
  pos : 0 < L
  low : 0 ≤ K
  high : K ≤ 26000
  bound : ∀ s ⊆ u, (s.card:ℝ) ≤ K*(projection s f L).card*(projection s w L).card
  fst : ∀ i ∈ u, 0 ≤ f i ∧ f i < 1
  snd : ∀ i ∈ u, 0 ≤ w i ∧ w i < 1
  many : (L:ℝ)^2 ≤ 4000*u.card

def addr (f w : α → ℝ) (p m : ℕ) (x : α) := (tile p (f x),tile m (w x))
def region (u : Finset α) (f w : α → ℝ) (p m : ℕ) (k : ℕ × ℕ) :=
  u.filter fun x => addr f w p m x = k
def patchOf (u : Finset α) (f w : α → ℝ) (p m : ℕ) (x : α) :=
  region u f w p m (addr f w p m x)
def Full (u : Finset α) (f w : α → ℝ) (L p m : ℕ) (x : α) : Prop :=
  (L:ℝ) ≤ 320*p*(projection (patchOf u f w p m x) f L).card
def frequent (u : Finset α) (f w : α → ℝ) (L p m : ℕ) :=
  u.filter (Full u f w L p m)

variable {u : Finset α} {f w : α → ℝ} {L p m : ℕ} {i j : α} {K : ℝ}

theorem mem_patch : j ∈ patchOf u f w p m i ↔
    j ∈ u ∧ tile p (f j) = tile p (f i) ∧ tile m (w j) = tile m (w i) := by
  simp only [patchOf,region,mem_filter,addr,Prod.mk.injEq]

theorem mem_freq : i ∈ frequent u f w L p m ↔ i ∈ u ∧ Full u f w L p m i := mem_filter

theorem Chart.flip (h : Chart u f w L K) : Chart u w f L K :=
  ⟨h.pos,h.low,h.high,fun s hs => by rw [mul_right_comm K];exact h.bound s hs,h.snd,h.fst,h.many⟩

namespace Chart
variable (h : Chart u f w L K) (hp : 0 < p) (hm : 0 < m) (hm' : m = L ∨ 10*m ≤ L)
include h hp hm hm'

theorem thin_count (k : ℕ × ℕ) :
    (((u.filter fun x => ¬Full u f w L p m x).filter fun x =>
        addr f w p m x = k).card:ℝ) * (320*(p:ℝ)*m) ≤ (6/5)*K*(L:ℝ)^2 := by
  let a := (u.filter fun x => ¬Full u f w L p m x).filter fun x => addr f w p m x = k
  change (a.card:ℝ) * _ ≤ _
  by_cases he : a.Nonempty
  · obtain ⟨x,hx⟩ := he
    have ha (y) (hy : y ∈ a) : y ∈ u ∧ addr f w p m y = k :=
      ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    have hi : a ⊆ patchOf u f w p m x := by
      intro y hy
      exact mem_filter.mpr ⟨(ha _ hy).1,(ha _ hy).2.trans (ha _ hx).2.symm⟩
    have ht : 320*(p:ℝ)*(projection (patchOf u f w p m x) f L).card ≤ L :=
      le_of_not_ge (mem_filter.mp (mem_filter.mp hx).1).2
    have hl : 320*(p:ℝ)*(projection a f L).card ≤ L :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (projection_mono hi f L)))
        (by positivity)).trans ht
    have hv := projection_inside (s := a) (f := w) (k := k.2) hm hm' (fun y hy =>
      ⟨(h.snd _ (ha _ hy).1).1,congrArg Prod.snd (ha _ hy).2⟩)
    have hh := mul_le_mul hl hv (by positivity) (Nat.cast_nonneg _)
    have hb := h.bound a (fun y hy => (ha y hy).1)
    linarith only [mul_le_mul_of_nonneg_left hh h.low,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 320*(p:ℝ)*m)]
  · have := h.low
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul]
    positivity

theorem many_full (hb : K*((u.image (addr f w p m)).card:ℝ) ≤ (p:ℝ)*m/20) :
    (L:ℝ)^2 ≤ 20000*(frequent u f w L p m).card := by
  let s := u.filter fun x => ¬Full u f w L p m x
  let t := u.image (addr f w p m)
  have hs : ∀ x ∈ s, addr f w p m x ∈ t :=
    fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1
  have ht := count_fibers hs (c := (6/5)*K*(L:ℝ)^2/(320*p*m))
    (fun k _ => (le_div_iff₀ (by positivity)).mpr (h.thin_count hp hm hm' k))
  have he : (s.card:ℝ) ≤ (6/5)*(L:ℝ)^2/(20*320) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
    rw [le_div_iff₀ (by norm_num)]
    apply (mul_le_mul_iff_of_pos_right (show 0 < (p:ℝ)*m by positivity)).mp
    linarith only [ht,mul_le_mul_of_nonneg_right hb (sq_nonneg (L:ℝ))]
  have hh : ((frequent u f w L p m).card:ℝ) + s.card = (u.card:ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := u) (Full u f w L p m)
  linarith only [he,hh,h.many,sq_nonneg (L:ℝ)]

end Chart
end
end Sorting
