module

public import Sorting.Bundle

@[expose] public section

/-!
# Spending a pivot and optionally advancing an entire group
-/

namespace Sorting.Stock
noncomputable section
open Finset Jitter

variable {I Ω Q : Type} [Fintype I] {c : Spec} {τ : I → Tag} {y : I → Span}
  {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ} {ω : Ω}
  {a dir : Bool} {x : Key} {z : ℝ} {v : Finset I} {u t : Finset Key}
  {s : Span} {d n j : ℕ} {p : I} {o : (I → Span) × Span}

theorem Bundle.separate (hb : Bundle c τ y a dir x z v) (hp : p ∈ bin τ (.pivot j)) :
    p ∉ v := by
  intro h
  have he := (mem_bin.mp (hb.sub h)).symm.trans (mem_bin.mp hp)
  have hh := before_rank a dir x
  rw [he,rank] at hh
  exact (lt_irrefl 1 hh)

variable [DecidableEq I]

theorem Bundle.costs (hb : Bundle c τ y a dir x z v) (hp : p ∈ bin τ (.pivot j))
    (hc : LocalRules c) :
    ∑ i ∈ insert p v, c.β (τ i) ≤ c.ν dir*v.card/2 := by
  have hv : (1:ℝ) ≤ v.card := by exact_mod_cast (hb.size.symm ▸ hc.mp : 0 < v.card)
  rw [sum_insert (hb.separate hp),value_bin c hb.sub,mem_bin.mp hp,Spec.β,
    cost,Spec.β,before_cost,Spec.ν]
  have hsrc : 8*first ≤ src dir := by
    apply le_trans _ (show second ≤ src dir by cases dir;exact c23;exact le_rfl)
    rw [first]
    norm_num [Tourney.credit]
    linarith only [second_p]
  have h₁ := mul_le_mul_of_nonneg_left hsrc c.h.bp.le
  have h₂ := mul_pos c.h.bp (src_p dir)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hv h₂.le]

def glue (p : I) (o : (I → Span) × Span) (i : I) := if i = p then o.2 else o.1 i

omit [Fintype I] in
theorem glue_at (hp : p ∉ v) {i : I} (hi : i ∈ v) : glue p o i = o.1 i :=
  ite_eq_right (by rintro rfl;contradiction)

omit [Fintype I] in
theorem glue_delta (hp : p ∉ v) (o : (I → Span) × Span) (y : I → Span) (B θ : ℝ) :
    delta (insert p v) y (glue p o) B θ =
      (o.2.fee B θ - (y p).fee B θ) + delta v y o.1 B θ := by
  rw [delta,sum_insert hp,delta]
  congr 1
  · rw [glue,ite_eq_left rfl]
  · exact sum_congr rfl fun i hi => by rw [glue_at hp hi]

namespace Engine
variable (h : Engine c τ y F P X)
include h

theorem use_long (hu : c.h.Active u) (hx : x ∈ u)
    (hw : ∀ k ∈ u, ¬loaded c τ (after a dir k))
    (hb : Bundle c τ y a dir x z v) (hp : p ∈ bin τ (.pivot j))
    (hω : P ω)
    (ho : Outcome X ω p v y dir (c.h.wants u a dir x) c.B c.θ (c.ν dir) (c.q dir) d o n) :
    Step c τ y X ω (patch (insert p v) (glue p o) y) (d+n) := by
  have he := hb.separate hp
  obtain ⟨w,hs,hh,hc⟩ := ho.bonus
  refine install (a := 2*c.q dir) h.state (h.here ω hω) (insert_nonempty p v)
    (hs.trans (subset_insert _ _)) ((card_le_card hs).trans (hb.size.le.trans h.rules.mc))
    ?_ ?_ ?_ ?_
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [mem_bin.mp hp];simp [rank]
    · rw [mem_bin.mp (hb.sub hi)]
      exact lt_trans Nat.zero_lt_one (before_rank _ _ _)
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [glue,ite_eq_left rfl];exact ho.pivot
    · rw [glue_at he hi];exact ho.unit i hi
  · intro i hi
    rcases hh with rfl|⟨b,hh,hb'⟩
    · simp at hi
    obtain ⟨k,hk,hk'⟩ := Layout.advance h.rules.staged hu hx hh (Layout.request_nn hu hh) (h.rules.fine dir)
    have hi' := hs hi
    rw [mem_bin.mp (hb.sub hi'),glue_at he hi']
    exact ⟨after a dir k,(c.correct_after h.rules.staged _ _ _ _).mpr ⟨hu.1 hk,
      hk' _ _ (h.state.source (hb.sub hi')).2 (hb' i hi)⟩,hw k hk,rank_step _ _ _ _,
      by rw [Spec.β,after_cost,Spec.q];ring⟩
  · rw [Nat.cast_add,glue_delta he]
    linarith only [hb.costs hp h.rules,hc]

theorem use_short {r : Key → ℝ} (hp : p ∈ bin τ (.pivot j)) (hω : P ω)
    (hs : s.Has (X p ω)) (hc : Coarse c.h.R c.g c.h.b (y p).len t r s d)
    (hb : (d:ℝ)+lg s.len-lg (y p).len ≤ -(c.h.b*c.g^2)) :
    Step c τ y X ω (patch {p} (fun _ => s) y) d := by
  refine install (a := 0) h.state (h.here ω hω) (singleton_nonempty p)
    (empty_subset _) (by simp) ?_ ?_ (by simp) ?_
  · intro i hi
    rw [mem_singleton.mp hi,mem_bin.mp hp];simp [rank]
  · intro i hi
    rw [mem_singleton.mp hi];exact ⟨hc.inside,hs⟩
  · have hh := (h.rules.star true).short_bill hc (h.state.unit p) rfl hb
    have hg : 2 ≤ c.g^2 := by nlinarith only [(h.rules.star true).big]
    have hv : c.β (τ p) ≤ c.h.b :=
      mul_le_of_le_one_right c.h.bp.le ((cmax _).trans cmax1)
    rw [delta,sum_singleton,sum_singleton,zero_mul]
    linarith only [hh,hv,mul_le_mul_of_nonneg_left hg c.h.bp.le]

end Engine
end
end Sorting.Stock
