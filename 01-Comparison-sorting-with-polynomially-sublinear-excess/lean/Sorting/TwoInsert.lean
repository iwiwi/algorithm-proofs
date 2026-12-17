module

public import Sorting.Insertion

@[expose] public section

/-!
# Inserting two items near a power of two

Let N be the number of gaps. If N = 2^r + e with 0 < e ≤ 2^(r-3),
order the two items first. Split the gap of the smaller into four
consecutive ranges of widths e, 2^(r-2), 2^(r-2), 2^(r-1).
Two tests identify the range. The costs of the remaining searches
sum to at most 2r-2 on every path.
-/

namespace Sorting.TwoInsert
noncomputable section
open Finset

variable {n : ℕ} {s : Finset (Fin n)} {x y : Fin n} {P Q : Promise n} {b : ℝ}

def Next (P : Promise n) (s : Finset (Fin n)) (b : ℝ) :=
  ∀ Q : Promise n, (∀ r, Q r → P r) → Known Q s → CanSort Q b

theorem Next.sub (h : Next P s b) (he : ∀ r, Q r → P r) : Next Q s b :=
  fun V hv => h V fun r hr => he r (hv r hr)

theorem threshold (hs : Known P s) (hx : x ∉ s) (t : ℕ)
    (hl : CanSort (fun r => P r ∧ gap s x r < t) b)
    (hr : CanSort (fun r => P r ∧ t ≤ gap s x r) b) :
    CanSort P (b+1) := by
  by_cases hp : ∃ r, P r
  · obtain ⟨r₀,h₀⟩ := hp
    rcases t with _|m
    · exact hr.mono (fun _ h => ⟨h,Nat.zero_le _⟩) (by linarith)
    rcases lt_or_ge m s.card with hm|hm
    · obtain ⟨w,hw,hg⟩ := gap_surj s r₀ m hm
      have hv (r : Rank n) (h : P r) : r w < r x ↔ m < gap s x r := by
        rw [← gap_lt_iff hw,hs.gap_eq h h₀ hw,hg]
      apply CanSort.test ⟨w,x,fun h => hx (h ▸ hw)⟩
      · exact hr.mono (fun r h => ⟨h.1,(hv r h.1).mp h.2⟩) le_rfl
      · exact hl.mono (fun r h => ⟨h.1,Nat.lt_succ_iff.mpr (le_of_not_gt
          (fun he => h.2 ((hv r h.1).mpr he)))⟩) le_rfl
    · exact hl.mono (fun r h => ⟨h,Nat.lt_succ_iff.mpr ((gap_le_card s x r).trans hm)⟩)
        (by linarith)
  · exact CanSort.empty hp

theorem sorted_cell {i j k lo : ℕ} (hs : Known P s) (hx : x ∉ s)
    (hy : y ∉ insert x s)
    (cont : Next P (insert y (insert x s)) b)
    (xy : ∀ r, P r → r x < r y) (win : ∀ r, P r → lo ≤ gap s x r ∧ gap s x r < lo+2^i)
    (hc : s.card+1 ≤ lo+2^j) (hk : j+i ≤ k) :
    CanSort P (b+(k:ℝ)) := by
  apply CanSort.mono (b := b + (j:ℝ) + i) _ (fun _ h => h)
  · have he : (j:ℝ)+i ≤ k := by exact_mod_cast hk
    linarith only [he]
  apply insert_budget hx i P hs lo win
  intro Q hQ hs'
  apply insert_budget hy j Q hs' (lo+1)
  · intro r hr
    have hl := (win r (hQ r hr)).1
    have h := gap_mono s (xy r (hQ r hr)).le
    have hg : gap (insert x s) y r = gap s y r + 1 := by
      rw [gap,gap,filter_insert,ite_eq_left (xy r (hQ r hr)),card_insert_of_notMem]
      exact fun he => hx (mem_filter.mp he).1
    have hh := gap_le_card s y r
    omega
  · exact cont.sub hQ

variable {a e : ℕ}

theorem small_gap (hs : Known P s) (hx : x ∉ s) (hy : y ∉ insert x s)
    (cont : Next P (insert y (insert x s)) b)
    (xy : ∀ r, P r → r x < r y)
    (hN : s.card+1 = 2^(a+3)+e) (he : e ≤ 2^a) :
    CanSort P (b + (↑(2*(a+3):ℕ):ℝ)) := by
  let k := 2*a+4
  have eq : b + (↑(2*(a+3):ℕ):ℝ) = b+(k:ℝ)+1+1 := by unfold k;push_cast;ring
  rw [eq]
  rw [pow_add] at hN
  norm_num at hN
  apply threshold hs hx (e+2^(a+1))
  · apply threshold (hs.weaken (fun _ h => h.1)) hx e
    · apply sorted_cell (i := a) (j := a+4) (lo := 0)
        (hs.weaken fun _ h => h.1.1) hx hy (cont.sub fun _ h => h.1.1)
        (fun r h => xy r h.1.1)
      · intro r h;have := h.2;omega
      · rw [pow_add];norm_num;omega
      · unfold k;omega
    · apply sorted_cell (i := a+1) (j := a+3) (lo := e)
        (hs.weaken fun _ h => h.1.1) hx hy (cont.sub fun _ h => h.1.1)
        (fun r h => xy r h.1.1)
      · exact fun _ h => ⟨h.2,h.1.2⟩
      · rw [pow_add];norm_num;omega
      · unfold k;omega
  · apply threshold (hs.weaken (fun _ h => h.1)) hx (e+2^(a+2))
    · apply sorted_cell (i := a+1) (j := a+3) (lo := e+2^(a+1))
        (hs.weaken fun _ h => h.1.1) hx hy (cont.sub fun _ h => h.1.1)
        (fun r h => xy r h.1.1)
      · intro r h
        have hl := h.1.2
        have hh := h.2
        rw [pow_succ (2:ℕ) (a+1)] at hh
        omega
      · rw [pow_add 2 a 3];norm_num;omega
      · unfold k;omega
    · apply sorted_cell (i := a+2) (j := a+2) (lo := e+2^(a+2))
        (hs.weaken fun _ h => h.1.1) hx hy (cont.sub fun _ h => h.1.1)
        (fun r h => xy r h.1.1)
      · intro r h
        refine ⟨h.2,?_⟩
        have hg := gap_le_card s x r
        rw [pow_add];norm_num;omega
      · rw [pow_add];norm_num;omega
      · unfold k;omega

theorem near (hs : Known P s) (hx : x ∉ s) (hy : y ∉ insert x s)
    (cont : Next P (insert y (insert x s)) b)
    (hN : s.card+1 = 2^(a+3)+e) (he : e ≤ 2^a) :
    CanSort P (b + (↑(2*(a+3):ℕ):ℝ) + 1) := by
  have hxy : x ≠ y := fun h => hy (h ▸ mem_insert_self _ _)
  apply CanSort.test ⟨x,y,hxy⟩
  · exact small_gap (hs.weaken fun _ h => h.1) hx hy (cont.sub fun _ h => h.1)
      (fun _ h => h.2) hN he
  · rw [mem_insert,not_or] at hy
    rw [insert_comm] at cont
    exact small_gap (hs.weaken fun _ h => h.1) hy.2 (by simp [hx,hxy])
      (cont.sub fun _ h => h.1)
      (fun r h => lt_of_le_of_ne (le_of_not_gt h.2)
        (fun he => hxy (r.injective he.symm))) hN he

end
end Sorting.TwoInsert
