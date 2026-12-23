module

public import Fast.CFilter

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F X R W D : Type} [Field F] [Fintype D] {l : ℕ}

theorem signs_inj (h2 : (2:F) ≠ 0) {x y : Bit} (e : chi F x = chi F y) : x = y := by
  rcases bit_alt x with rfl|rfl <;> rcases bit_alt y with rfl|rfl <;> try rfl
  · rw [chi_zero,chi_one] at e
    exact (h2 (by rw [show (2:F)=1+1 by norm_num,← sub_neg_eq_add,sub_eq_zero]; exact e)).elim
  · rw [chi_one,chi_zero] at e
    exact (h2 (by rw [show (2:F)=1+1 by norm_num,← sub_neg_eq_add,sub_eq_zero]; exact e.symm)).elim

theorem ones_bound {x y : Bits D} {s : Finset D} (hs : s.card ≤ l)
    (h : ∀ i, i ∉ s → x i = y i) : ones x ≤ ones y+l := by
  classical
  apply le_trans (b:=((Finset.univ.filter fun i => y i = 1) ∪ s).card)
  · apply Finset.card_le_card
    intro i hi
    by_cases e : i ∈ s
    · exact Finset.mem_union_right _ e
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(h i e).symm.trans (Finset.mem_filter.mp hi).2⟩)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hs _)

/-- A sign determined by a small difference of two arbitrarily large weights. -/
theorem difference (h2 : (2:F) ≠ 0) (hf : Large F (2*l)) :
    ∃ f : F → F, Horner f (2*l+1) ∧ ∀ a b : ℕ, a ≤ b+l → b ≤ a+l →
      f (2*(b:F)-2*(a:F)) = chi F (a:Bit)*chi F (b:Bit) := by
  let z := fun i : ℕ => (↑(2*l):F) - 2*i
  have hz : ∀ i ∈ Finset.range (2*l+1), ∀ j ∈ Finset.range (2*l+1), z i = z j → i = j := by
    intro i hi j hj e
    exact hf _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (mul_left_cancel₀ h2 (sub_right_inj.mp e))
  obtain ⟨f,h,e⟩ := interpolate _ z hz (fun i => chi F (↑i+(l:Bit)))
  rw [Finset.card_range] at h
  refine ⟨f,h,fun a b ha hb => ?_⟩
  let i := a+l-b
  have he : i+b=a+l := by unfold i; omega
  have hu : (2*(b:F)-2*(a:F)) = z i := by
    unfold z
    have h' : (i:F)+b=a+(l:F) := by rw [← Nat.cast_add,← Nat.cast_add,he]
    push_cast
    linear_combination 2*h'
  have hv : (i:Bit)+l = a+(b:Bit) := by
    have h' : (i:Bit)+b=a+(l:Bit) := by
      rw [← Nat.cast_add,← Nat.cast_add,he]
    calc
      _ = (↑i+↑b)+(↑b+(l:Bit)) := by rw [add_assoc,← add_assoc (b:Bit),bit_twice,zero_add]
      _ = _ := by rw [h',add_comm (b:Bit),add_assoc,← add_assoc (l:Bit),bit_twice,zero_add]
  rw [hu,e _ (Finset.mem_range.mpr (by unfold i; omega)),hv,chi_add]

variable [Fintype X] [DecidableEq X] [Fintype R] [Fintype W] [Fintype F]
  {E U M B H : Mat F X X} {T : Mat F R W} {b c : ℕ}

def factorCost (l b c : ℕ) := 8^(2*l+2)*(b+c+2)

/-- Conjugate by the product of selected involutions using only a pencil
and a fixed number of applications of the middle map. -/
theorem bounded_conjugation (h2 : (2:F) ≠ 0) (hf : Large F (2*l))
    (hu : U ⊚ E = idm F X) (d : X → Bits D) (w : F)
    (hb : E ⊚ B = diag (fun x => w-2*↑(ones (d x))) ⊚ E)
    (hh : E ⊚ H = diag (fun x => chi F (∑ i, d x i)) ⊚ E)
    (hm : ∀ i j, freq E U M i j ≠ 0 → ∃ s : Finset D, s.card ≤ l ∧
       ∀ k, k ∉ s → d i k = d j k)
    (bc : Encoded T B b) (mc : Encoded T M c) :
    Encoded T (H ⊚ M ⊚ H) (factorCost l b c) := by
  obtain ⟨f,hp,he⟩ := difference h2 hf
  obtain ⟨N,hn,en⟩ := filter_cost hu hb bc mc hp
  have eq : freq E U N = freq E U (H ⊚ M ⊚ H) := by
    funext i j
    rw [freq_right hu hh,freq_left hh,en,sum_bit,sum_bit]
    by_cases e : freq E U M i j = 0
    · simp [e]
    obtain ⟨s,hs,h⟩ := hm i j e
    have h' := ones_bound hs h
    have h'' := ones_bound hs (x:=d j) (y:=d i) (fun k hk => (h k hk).symm)
    rw [show w-2*(ones (d i):F)-(w-2*(ones (d j):F)) =
      2*(ones (d j):F)-2*(ones (d i):F) by ring,he _ _ h' h'']
    ring
  have en' := congrArg (fun K => U ⊚ K ⊚ E) eq
  simp only [un_freq hu] at en'
  rw [← en']
  exact hn

end Fast.Cascade
