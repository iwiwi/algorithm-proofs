module

public import Sorting.Live.Move

@[expose] public section

/-!
# The cost and invariants of inserting one ready label
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

theorem packed_move (h : Packed u f) (hu : v ⊆ u) (b : ℝ) :
    Packed v (fun x => move b (f x)) := by
  intro i w hw hb
  rcases eq_empty_or_nonempty w with he|he
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg q.sp.le (q.dp i).le
  apply h i w (hw.trans hu)
  obtain ⟨a,ha⟩ := hb
  obtain ⟨x,hx,hmin⟩ := exists_min_image w (fun z => (f z).look) he
  refine ⟨(f x).look,fun y hy => ?_⟩
  have cy := ha y hy
  have cx := ha x hx
  have hx' := was_live cx.1
  have hy' := was_live cy.1
  have hl := left_expand b (hmin y hy)
  refine ⟨hy'.1,hmin y hy,?_⟩
  change left b (f y).look - left b (f x).look ≥ (f y).look - (f x).look at hl
  linarith only [hx'.2,hy'.2,cx.2.1,cy.2.2,hl]

theorem due_step (hy : y ∈ u) (he : (f y).done) (b : ℝ) :
    (due (u.erase y) (fun z => move b (f z))).card + 1 = (due u f).card := by
  have h₁ : y ∈ due u f := mem_filter.mpr ⟨hy,he⟩
  have h₂ : due (u.erase y) (fun z => move b (f z)) = (due u f).erase y := by
    ext
    simp only [due,mem_filter,mem_erase,move_done,and_assoc]
  rw [h₂,card_erase_add_one h₁]

theorem advance (hy : y ∈ u) {k : ℕ} (he : f y = .ready k)
    (hr : y ∉ r) (hs : Sound P r u f) (h : Packed u f)
    (hQ : ∀ ρ, Q ρ → P ρ) (hR : Known Q (insert y r)) (hp : ∃ ρ, Q ρ) :
    ∃ f' : q.Map n, Sound Q (insert y r) (u.erase y) f' ∧ Packed (u.erase y) f' ∧
        (k:ℝ) + Φ (u.erase y) f' ≤ Φ u f + q.reserve := by
  obtain ⟨b,hb⟩ := locate hR hp
  let f' := fun z => move b (f z)
  refine ⟨f',?_,packed_move h (erase_subset _ _) _,?_⟩
  · intro x hx
    apply move_cert _ hr hQ hb
    rw [card_erase_add_one hy,due_step hy (show (f y).done by rw [he];trivial)]
    exact hs x (mem_erase.mp hx).2
  · have hu := sum_le_sum (s := u.erase y) (fun z _ => fee_move b (f z))
    rw [sum_add_distrib] at hu
    have hh := reserve_covers (u := u.erase y) (f := f)
      (fun j w hw => h j w (hw.trans (erase_subset y _))) b
    have he' := add_sum_erase u (fun z => q.fee (f z)) hy
    rw [he,fee] at he'
    unfold Φ f'
    linarith only [he',hu,hh]

theorem ready_item (hd : due u f ≠ ∅) (hs : Sound P r u f) :
    ∃ y ∈ u, ∃ k, f y = .ready k ∧ ∃ b : ℕ, ∀ ρ, P ρ →
        b ≤ gap r y ρ ∧ gap r y ρ < b + 2^k := by
  obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp hd
  obtain ⟨hu,hf⟩ := mem_filter.mp hy
  have he := hs y hu
  have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hd)
  cases hv : f y with
  | wait => rw [hv] at hf;contradiction
  | ready k =>
    rw [hv] at he
    obtain ⟨b,hb⟩ := he
    refine ⟨y,hu,k,hv,b,fun ρ hρ => ?_⟩
    have hr := hb ρ hρ
    omega

end
end Sorting.Live.Board
