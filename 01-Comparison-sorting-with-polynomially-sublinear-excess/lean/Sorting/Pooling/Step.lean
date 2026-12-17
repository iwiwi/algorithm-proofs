module

public import Sorting.Pooling.Process

@[expose] public section

/-!
# Preservation and accounting for one group
-/

namespace Sorting.Pooling.Process
open Finset

noncomputable section


open scoped Classical
variable {I A D Q Ω : Type} {g : I → Ω → ℝ} {ω : Ω} {s : StateOf I D}
  {o : Act I D} {w : D → ℝ} {a : Lot I A} {d : ℕ}
  [DecidableEq I] [Fintype A] [Fintype D] {r : Process A D}

theorem valid_next (ha : r.Fits a) (hs : r.Valid a g ω s)
    (ho : r.Outcome a g s.left s.v w ω o d) :
    r.Valid a g ω (update s o) := by
  obtain ⟨hp,⟨hu,hv,_,hv',hr⟩,hh,hl,hd,he⟩ := hs
  obtain ⟨h₁,h₂,_,_,ht,hg,hf,_⟩ := ho
  have h₃ := h₁.trans hl
  have h₄ := h₂.trans hv
  have h₅ := ht.trans h₃
  refine ⟨?_,⟨union_subset hu h₅,sdiff_subset.trans hv,?_,?_,?_⟩,?_,
    sdiff_subset.trans hl,?_,?_⟩
  · intro i
    unfold Good
    dsimp only [update]
    split
    next hi => exact hg i hi
    next => exact hp i
  · exact disjoint_of_subset_left (union_subset hu h₅) (disjoint_of_subset_right
      (sdiff_subset.trans hv) ha.1)
  · intro i hi
    have hk := mem_sdiff.mp hi
    have hn := disjoint_right.mp ha.1 (hv hk.1)
    have hn' : i ∉ o.u ∪ o.v := fun hm => (mem_union.mp hm).elim (fun h => hn (h₃ h)) hk.2
    dsimp only [update]
    rw [ite_eq_right hn',hv' i hk.1]
  · intro i hi hi'
    have hn : i ∉ o.u ∪ o.v := fun hm => (mem_union.mp hm).elim (fun h => hi (h₃ h)) (fun h => hi' (h₄ h))
    dsimp only [update]
    rw [ite_eq_right hn,hr i hi hi']
  · intro i hi
    dsimp only [update]
    rcases mem_union.mp hi with hi|hi
    · have hn := disjoint_right.mp hd hi
      have hn' := disjoint_left.mp ha.1 (hu hi)
      have hh' : i ∉ o.u ∪ o.v := fun hm => (mem_union.mp hm).elim
        (fun h => hn (h₁ h)) (fun h => hn' (h₄ h))
      rw [ite_eq_right (show i ∉ o.sent from fun h => hn (h₁ (ht h))),ite_eq_right hh']
      exact hh i hi
    · rw [ite_eq_left hi,ite_eq_left (mem_union_left _ (ht hi))]
      exact hf i hi
  · apply disjoint_left.mpr
    intro i hi hi'
    have hk := mem_sdiff.mp hi
    exact (mem_union.mp hi').elim (disjoint_left.mp hd hk.1) (fun h => hk.2 (ht h))
  · intro i hi
    have hk := mem_sdiff.mp hi
    have hn := disjoint_left.mp ha.1 (hl hk.1)
    have hn' : i ∉ o.u ∪ o.v := fun hm => (mem_union.mp hm).elim hk.2 (fun h => hn (h₄ h))
    dsimp only [update]
    rw [ite_eq_right hn',he i hk.1]

variable [Fintype I]

theorem update_price (hs : r.Valid a g ω s)
    (ho : r.Outcome a g s.left s.v w ω o d) :
    total r.B (update s o).z - total r.B s.z = bill r.B a.z o.z (o.u ∪ o.v) := by
  have hu (i) (hi : i ∈ o.u ∪ o.v) : s.z i = a.z i := by
    rcases mem_union.mp hi with hi|hi
    · exact hs.2.2.2.2.2 i (ho.1 hi)
    · exact hs.2.1.2.2.2.1 i (ho.2.1 hi)
  rw [total,total,←sum_sub_distrib,bill]
  apply Eq.trans (sum_subset (s₁ := o.u ∪ o.v) (subset_univ _) ?_).symm
  · apply sum_congr rfl
    intro i hi
    dsimp only [update]
    rw [ite_eq_left hi,hu i hi]
  · intro i _ hi
    dsimp only [update]
    rw [ite_eq_right hi,sub_self]

omit [Fintype I] in
theorem update_counts (hs : r.Valid a g ω s) (ho : r.Outcome a g s.left s.v w ω o d) :
    (update s o).toLot.counts - s.toLot.counts = tally o.f o.sent := by
  have ht := ho.2.2.2.2.1
  have hd := (disjoint_of_subset_left (ht.trans ho.1) hs.2.2.2.2.1).symm
  have hh : tally (update s o).f s.u = tally s.f s.u := tally_eq (fun i hi =>
    ite_eq_right (disjoint_left.mp hd hi))
  have hv : tally (update s o).f o.sent = tally o.f o.sent :=
    tally_eq (fun _ hi => ite_eq_left hi)
  change tally (update s o).f (s.u ∪ o.sent) - tally s.f s.u = _
  rw [tally_union _ hd,hh,hv,add_sub_cancel_left]


variable {stop : Finset I → Finset I → Prop}
  {f : Ω → Q → Bool} {P : Ω → Prop}

omit [DecidableEq I] in
theorem mass_eq (r : Process A D) (a : Lot I A) (g : I → Ω → ℝ)
    (stop : Finset I → Finset I → Prop) (s : StateOf I D) :
    (r.stream a g stop).mass s = s.left.card := tally_sum _ _

theorem update_step (ha : r.Fits a) (hs : r.Valid a g ω s)
    (ho : r.Outcome a g s.left s.v w ω o d) :
    (r.stream a g stop).Step w s ω (update s o) d := by
  have hh := update_price hs ho
  have hc := update_counts hs ho
  have hn := valid_next ha hs ho
  obtain ⟨hu,hv,hp,hm,ht,_,_,he⟩ := ho
  have h₁ := card_le_card hu
  have h₂ := card_le_card hv
  have h₃ : (s.left.card:ℝ) - ((update s o).left.card:ℝ) = o.u.card := by
    dsimp only [update]
    rw [card_sdiff_of_subset hu,Nat.cast_sub h₁,sub_sub_cancel]
  have h₄ : (s.v.card:ℝ) - ((update s o).v.card:ℝ) = o.v.card := by
    dsimp only [update]
    rw [card_sdiff_of_subset hv,Nat.cast_sub h₂,sub_sub_cancel]
  have h₅ : tally a.f s.left - tally a.f (update s o).left = tally a.f o.u := by
    dsimp only [update]
    rw [tally_sub a.f hu,sub_sub_cancel]
  refine ⟨hn,?_,
    tally_le _ sdiff_subset,?_,?_,?_⟩
  · dsimp only [stream,update]
    rw [card_sdiff_of_subset hu,card_sdiff_of_subset hv]
    omega
  · rw [mass_eq,mass_eq,h₃]
    exact hm
  · rw [mass_eq,mass_eq,h₃]
    dsimp only [stream]
    rw [hc]
    exact (tally_cap _ _).weaken (Nat.cast_le.mpr (card_le_card ht))
  · rw [mass_eq,mass_eq,h₃]
    dsimp only [stream]
    rw [h₅,hc,move_value,tally_value,tally_value]
    linarith only [he,hh,congrArg (fun x : ℝ => r.extra*x) h₄]

theorem works (ha : r.Fits a) (hw : r.Rules a f P g stop) : (r.stream a g stop).Works f P := by
  intro s hd w hv U hu hs
  by_cases hh : ∃ ω, U ω
  · obtain ⟨ω,hω⟩ := hh
    have he : r.Valid a g ω s := hs ω hω
    have ht := hw s.left he.2.2.2.1 s.v he.2.1.2.1 hd w hv
    apply Game.ret (ht.mono hu (fun _ _ _ _ h => h)) (fun o _ => update s o)
    exact fun _ h _ _ ho => update_step ha (hs _ h) ho
  · exact Game.done s (fun ω h => (hh ⟨ω,h⟩).elim)


end
end Sorting.Pooling.Process
