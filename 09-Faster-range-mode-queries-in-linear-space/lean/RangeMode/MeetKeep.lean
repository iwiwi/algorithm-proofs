module

public import RangeMode.MeetLists

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

theorem count_image {n m : Nat} {S T : Mask} (f : Vec)
    (h : ∀ i < n, S i → f i < m ∧ T (f i))
    (inj : ∀ i < n, ∀ j < n, S i → S j → f i = f j → i=j) :
    weight n S ≤ weight m T := by
  let u := fun i j => S i && decide (f i = j)
  have he (i : Nat) (hi : i < n) : bit (S i) = weight m (u i) := by
    cases hx : S i with
    | false => simp [u,hx,weight,bit,total_const]
    | true =>
      simp only [u,hx,Bool.true_and,weight]
      exact (Mix.indicator (h _ hi hx).1).symm
  rw [weight,total_congr he]
  unfold weight
  rw [total_flip]
  apply total_le
  intro j _
  by_cases ht : T j
  · rw [bit_eq ht]
    apply total_single
    intro i hi k hk ha hb
    simp [u] at ha hb
    exact inj i hi k hk ha.1 hb.1 (ha.2.trans hb.2.symm)
  · apply Nat.le_trans (Nat.le_of_eq (total_eq_zero _))
    · exact Nat.zero_le _
    intro i hi
    have hu : ¬u i j := by
      intro hv
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hv
      exact ht (of_decide_eq_true h₂ ▸ (h i hi h₁).2)
    simp [hu]

namespace Items

theorem keeps_live {l r : Items} {p : Shape} {s u i : Nat}
    (h : (l.input r p s).keep i u) : l.live p s u := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (Bool.and_eq_true_iff.mp h).1

theorem kept {l r : Items} {p : Shape} {i : Nat} (s : Nat)
    (h : l.fits p) (hi : i < p.depth) :
    weight p.P ((l.input r p s).keep (i+1)) ≤ l.hits r p s i := by
  apply count_image (l.inv p s)
  · intro u _ hh
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (keeps_live hh)
    have hk := of_decide_eq_true ha
    refine ⟨hk,?_⟩
    have he := Sift.Inputs.last hh
    change 1 = bit (r.find p s i (p.image s l.token i u)) at he
    change r.find p s i (p.val s l.token i (l.inv p s u))
    rw [← Shape.image_ok s _ (Nat.le_of_lt_succ hi) (Nat.lt_of_lt_of_le hk h.1),
      of_decide_eq_true hb]
    exact Classical.byContradiction (fun h' => by simp [bit,h'] at he)
  · intro u _ v _ hu hv he
    have h₁ := of_decide_eq_true (Bool.and_eq_true_iff.mp (keeps_live hu)).2
    have h₂ := of_decide_eq_true (Bool.and_eq_true_iff.mp (keeps_live hv)).2
    rw [he,h₂] at h₁
    exact h₁.symm

end Items

end RangeMode.Meet
