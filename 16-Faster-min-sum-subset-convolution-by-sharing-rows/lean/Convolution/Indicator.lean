module

public import Convolution.Sums

@[expose] public section
set_option autoImplicit false

/-! Counts of Boolean and propositional indicators. -/

namespace MSSC

variable {A B : Type}

/-- A Boolean incidence as a natural number. -/
def hit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

@[simp] theorem hit_yes {p : Prop} [Decidable p] (hp : p) : hit p = 1 := by simp [hit,hp]
@[simp] theorem hit_no {p : Prop} [Decidable p] (hp : ¬p) : hit p = 0 := by simp [hit,hp]

theorem at_most_one {xs : List A} (hn : xs.Nodup) (p : A → Prop) [DecidablePred p]
    (u : ∀ i ∈ xs, ∀ j ∈ xs, p i → p j → i = j) :
    mass xs (fun i => hit (p i)) ≤ 1 := by
  by_cases h : ∃ i ∈ xs, p i
  · obtain ⟨i, hi, h⟩ := h
    letI := Classical.typeDecidableEq A
    rw [mass_single hn hi]
    · simp [h]
    · exact fun j hj ne => hit_no fun hp => ne (u j hj i hi hp h)
  · rw [mass_vanish (fun i hi => hit_no (fun hp => h ⟨i, hi, hp⟩))]
    exact Nat.zero_le _

theorem union_cost {xs : List A} (p : A → Prop) [DecidablePred p]
    {bad : Prop} [Decidable bad] (h : bad → ∃ i ∈ xs, p i) :
    hit bad ≤ mass xs (fun i => hit (p i)) := by
  by_cases hb : bad
  · obtain ⟨i, hi, hp⟩ := h hb
    simpa only [hit_yes hp, hit_yes hb] using mass_mem_le hi (fun j => hit (p j))
  · simp [hb]

end MSSC
