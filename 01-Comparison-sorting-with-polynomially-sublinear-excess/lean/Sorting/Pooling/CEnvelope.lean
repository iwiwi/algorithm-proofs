module

public import Sorting.Pooling.CRequest

@[expose] public section

/-!
# Pricing finitely many possibly overlapping demands
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section


open Tourney (TestFn)
variable {A : Type} {K c δ b x y : ℝ} {F : ℝ → ℝ} {w p : A → ℝ} {s : Finset A}

def skirt (K δ c b x : ℝ) := max (b-K*max (|x-c|-δ) 0) 0

theorem skirt_at (h : |x-c| ≤ δ) (hb : 0 ≤ b) : skirt K δ c b x = b := by
  rw [skirt,max_eq_right (sub_nonpos.mpr h),mul_zero,sub_zero,max_eq_left hb]

theorem skirt_le (hk : 0 ≤ K) (hb : 0 ≤ b) : skirt K δ c b x ≤ b :=
  max_le (sub_le_self _ (mul_nonneg hk (le_max_right _ _))) hb

theorem skirt_lip (hk : 0 ≤ K) (δ c b x y : ℝ) :
    |skirt K δ c b x - skirt K δ c b y| ≤ K*|x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,←mul_sub,abs_mul,abs_of_nonneg hk]
  apply mul_le_mul_of_nonneg_left _ hk
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_right]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_cancel_right,abs_sub_comm]

theorem skirt_near (hk : 0 < K) (hb : b ≤ 1) (h : 0 < skirt K δ c b x) :
    |x-c| ≤ δ + 1/K := by
  have he : 0 < b-K*max (|x-c|-δ) 0 := lt_of_not_ge (fun hh =>
    h.not_ge (max_le hh le_rfl))
  rw [←sub_le_iff_le_add',le_div_iff₀ hk]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (|x-c|-δ) 0) hk.le,hb,he]

theorem max_test {G : ℝ → ℝ} (hf : TestFn F K) (hg : TestFn G K) :
    TestFn (fun x => max (F x) (G x)) K := by
  refine ⟨hf.nn,fun x hx => ⟨(hf.unit x hx).1.trans (le_max_left _ _),
    max_le (hf.unit x hx).2 (hg.unit x hx).2⟩,?_⟩
  have hd (x y) (hx : In01 x) (hy : In01 y) :
      max (F x) (G x) - max (F y) (G y) ≤ K*|x-y| := by
    rw [sub_le_iff_le_add]
    apply max_le
    · exact le_add_of_sub_left_le (by
        linarith only [(abs_le.mp (hf.lip x y hx hy)).2,le_max_left (F y) (G y)])
    · exact le_add_of_sub_left_le (by
        linarith only [(abs_le.mp (hg.lip x y hx hy)).2,le_max_right (F y) (G y)])
  intro x y hx hy
  exact abs_sub_le_iff.mpr ⟨hd _ _ hx hy,by rw [abs_sub_comm];exact hd _ _ hy hx⟩

theorem envelope (hk : 0 < K) (δ : ℝ) (p : A → ℝ)
    (hu : ∀ i ∈ s, In01 (w i)) :
    ∃ F, TestFn F K ∧ (∀ x i, i ∈ s → |x-p i| ≤ δ → w i ≤ F x) ∧
      ∀ x, 0 < F x → ∃ i ∈ s, |x-p i| ≤ δ+1/K ∧ F x ≤ w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,⟨hk.le,fun _ _ => ⟨le_rfl,zero_le_one⟩,
      fun _ _ _ _ => by simpa using mul_nonneg hk.le (abs_nonneg _)⟩,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,hg,hh⟩ := ih (fun j hj => hu j (mem_insert_of_mem hj))
    have hw := hu i (mem_insert_self _ _)
    have ht : TestFn (skirt K δ (p i) (w i)) K :=
      ⟨hk.le,fun _ _ => ⟨le_max_right _ _,(skirt_le hk.le hw.1).trans hw.2⟩,fun _ _ _ _ =>
        skirt_lip hk.le _ _ _ _ _⟩
    refine ⟨_,max_test hf ht,?_,?_⟩
    · intro x j hj h
      rcases mem_insert.mp hj with rfl|hj
      · exact (skirt_at (K := K) h hw.1).symm.le.trans (le_max_right _ _)
      · exact (hg _ _ hj h).trans (le_max_left _ _)
    · intro x hx
      rcases le_total (f x) (skirt K δ (p i) (w i) x) with h|h
      · rw [max_eq_right h] at hx ⊢
        exact ⟨i,mem_insert_self _ _,skirt_near hk hw.2 hx,skirt_le hk.le hw.1⟩
      · rw [max_eq_left h] at hx ⊢
        obtain ⟨j,hj,hj'⟩ := hh _ hx
        exact ⟨j,mem_insert_of_mem hj,hj'⟩

end
end Sorting.Crown
