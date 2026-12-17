module

public import Sorting.Replenish

@[expose] public section

/-!
# Turning a full stock into disjoint matched pairs
-/

namespace Sorting
noncomputable section
open Finset Match

theorem Layout.Final.errors {h : Layout} {x : Key} {a : Bool} {s : Span}
    (hs : h.Final a x s) :
    |s.len-h.len a x| ≤ 6*h.e ∧ |s.mid-h.mid x| ≤ 3*h.e := by
  simp only [Final,W,ite_true,Bool.false_eq_true,ite_false,abs_le] at hs
  simp only [Span.len,Span.mid,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hs.1.1,hs.1.2,hs.2.1,hs.2.2]

theorem Layout.matching {h : Layout} {x : Key} {s t : Span}
    (hx : x ∈ h.keys) (hs : h.Final true x s) (ht : h.Final false x t) :
    Aligned s t h.T h.b ∧ Aligned s.rev t.rev h.T h.b := by
  have hh : 6*h.e ≤ h.b*h.T/100 := by
    linarith only [h.ewiden,mul_le_mul_of_nonneg_left h.low h.bp.le,h.bp]
  apply (h.curve hx).both (hs.errors.1.trans hh) (ht.errors.1.trans hh)
  apply (abs_sub_le _ (h.mid x) _).trans
  rw [abs_sub_comm (h.mid x)]
  exact (by linarith only [hs.errors.2,ht.errors.2,hh])

theorem Layout.Whole.errors {h : Layout} {x : Key} {a : Bool} {s : Span}
    (hd : h.direct = true) (hs : h.Whole a x s) :
    |s.len-4*h.len a x| ≤ 10*h.w ∧ |s.mid-h.mid x| ≤ 5*h.w := by
  simp only [Whole,U,V,hd,ite_true,abs_le] at hs
  simp only [Span.len,Span.mid,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hs.1.1,hs.1.2,hs.2.1,hs.2.2]

theorem Match.Target.four {b T d w : ℝ} (h : Target b T d w) :
    Target b (T*4) (4*d) (4*w) := by
  refine ⟨mul_pos h.tp (by norm_num),h.bp,h.small,?_,?_,?_,?_,?_⟩
  · linarith only [h.dmin]
  · linarith only [h.dmax]
  · linarith only [h.wmin]
  · linarith only [h.wmax]
  · linarith only [h.curve]

theorem Layout.done_matching {h : Layout} {x : Key} {s t : Span}
    (hx : x ∈ h.keys) (hs : h.Done true x s) (ht : h.Done false x t) :
    Aligned s t h.target h.b ∧ Aligned s.rev t.rev h.target h.b := by
  cases hd : h.direct
  · simp only [Done,target,level,hd,Bool.false_eq_true,ite_false,pow_zero,mul_one] at hs ht ⊢
    exact matching hx hs ht
  · simp only [Done,target,level,hd,ite_true,show (2:ℝ)^2 = 4 by norm_num] at hs ht ⊢
    have ha := hs.1.errors hd
    have hb := ht.1.errors hd
    have hh : 10*h.w ≤ h.b*(h.T*4)/100 := by linarith only [hs.2,h.wpos]
    apply (h.curve hx).four.both (ha.1.trans hh) (hb.1.trans hh)
    apply (abs_sub_le _ (h.mid x) _).trans
    rw [abs_sub_comm (h.mid x)]
    linarith only [ha.2,hb.2,hh]

namespace Stock
variable {I : Type} [Fintype I] [DecidableEq I] {c : Spec} {τ : I → Tag} {y : I → Span}
  {u : Finset Key} {x : Key} {i j m n : ℕ} {l r w : Finset I} {T b : ℝ}

omit [Fintype I] in
theorem add_pairs (keep : I → Prop)
    (hl : l ⊆ w) (hr : r ⊆ w) (h₁ : n ≤ l.card) (h₂ : n ≤ r.card)
    (hd : ∀ i ∈ l, ∀ j ∈ r, i ≠ j ∧ Aligned (y i) (y j) T b ∧
      Aligned (y i).rev (y j).rev T b)
    (hk : ∀ i, keep i → i ∉ l ∧ i ∉ r)
    (hw : ∀ i, keep i → i ∈ w)
    (ha : ∀ t : Finset I, (∀ i, keep i → i ∈ t) → Pairs y T b t m) :
    Pairs y T b w (m+n) := by
  induction n generalizing w l r with
  | zero => exact ha w hw
  | succ n ih =>
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.succ_pos n).trans_le h₁)
    obtain ⟨j,hj⟩ := card_pos.mp ((Nat.succ_pos n).trans_le h₂)
    obtain ⟨hne,hs,ht⟩ := hd i hi j hj
    apply Pairs.more (hl hi) (mem_erase.mpr ⟨hne.symm,hr hj⟩) hs ht
    apply ih (l := l.erase i) (r := r.erase j)
    · intro k h
      obtain ⟨he,h⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨(hd k h j hj).1,mem_erase.mpr ⟨he,hl h⟩⟩
    · intro k h
      obtain ⟨he,h⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨he,mem_erase.mpr ⟨(hd i hi k h).1.symm,hr h⟩⟩
    · rw [card_erase_of_mem hi];omega
    · rw [card_erase_of_mem hj];omega
    · exact fun _ h _ h' => hd _ (mem_erase.mp h).2 _ (mem_erase.mp h').2
    · intro k h
      exact ⟨fun ht => (hk k h).1 (mem_erase.mp ht).2,fun ht => (hk k h).2 (mem_erase.mp ht).2⟩
    · intro k h
      exact mem_erase.mpr ⟨fun he => (hk k h).2 (he.symm ▸ hj),
        mem_erase.mpr ⟨fun he => (hk k h).1 (he.symm ▸ hi),hw k h⟩⟩

def saved (τ : I → Tag) (u : Finset Key) (i : I) :=
  ∃ x ∈ u, ∃ a, τ i = .goal a x

theorem Stable.pairs (h : Stable c τ y)
    (hs : ∀ x ∈ u, ∀ a, loaded c τ (.goal a x))
    (hw : ∀ i, saved τ u i → i ∈ w) :
    Pairs y c.h.target c.h.b w (u.card*c.cap) := by
  induction u using Finset.induction_on generalizing w with
  | empty => rw [card_empty,zero_mul];exact .nil _
  | @insert x u hx ih =>
    rw [card_insert_of_notMem hx,add_mul,one_mul]
    have hh (a : Bool) : bin τ (.goal a x) ⊆ w :=
      fun i hi => hw i ⟨x,mem_insert_self _ _,a,mem_bin.mp hi⟩
    apply add_pairs (saved τ u) (hh true) (hh false)
      (hs x (mem_insert_self _ _) true) (hs x (mem_insert_self _ _) false)
    · intro i hi j hj
      have hi' : x ∈ c.h.keys ∧ c.h.Done true x (y i) := h.in_bin hi
      have hj' : x ∈ c.h.keys ∧ c.h.Done false x (y j) := h.in_bin hj
      refine ⟨?_,Layout.done_matching hi'.1 hi'.2 hj'.2⟩
      rintro rfl
      have := (mem_bin.mp hi).symm.trans (mem_bin.mp hj)
      simp at this
    · rintro i ⟨k,hk,a,he⟩
      have e : k ≠ x := fun h => hx (h ▸ hk)
      simp [he,e]
    · rintro i ⟨k,hk,a,he⟩
      exact hw i ⟨k,mem_insert_of_mem hk,a,he⟩
    · exact fun _ => ih (fun k hk => hs k (mem_insert_of_mem hk))

theorem Full.matching (h : Full c τ) (hy : Stable c τ y) :
    ∃ m, Pairs y c.h.target c.h.b univ m ∧ c.h.keys.card*c.cap ≤ 5*m := by
  obtain ⟨u,_,hu,hs⟩ := h
  refine ⟨_,hy.pairs hs (fun _ _ => mem_univ _),?_⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

end Stock
end
end Sorting
