module

public import Sorting.Pooling.Curve
public import Sorting.Dilate

@[expose] public section

/-!
# Settling a matching with different mark sizes on different edges
-/

namespace Sorting.Pooling.Pair
open Finset
noncomputable section

variable {I : Type} [DecidableEq I] {z : I → Span} {u : Finset I} {L B T θ : ℝ}
  {k m : ℕ} {P : (I → ℝ) → Prop}

def Good (s a : Span) (L B θ : ℝ) : Prop :=
  ∃ T k, Control L B θ T k ∧ Aligned s a T (tilt B) ∧ Aligned s.rev a.rev T (tilt B)

/-- A matching witnessed by removing disjoint endpoints one pair at a time. -/
inductive Pairs (z : I → Span) (L B θ : ℝ) : Finset I → ℕ → Prop where
  | nil (u : Finset I) : Pairs z L B θ u 0
  | more {u : Finset I} {x y : I} {m : ℕ} :
    x ∈ u → y ∈ u.erase x →
    Good (z x) (z y) L B θ →
    Pairs z L B θ ((u.erase x).erase y) m → Pairs z L B θ u (m+1)

def Settled (u : Finset I) (z : I → Span) (L B θ : ℝ) (m : ℕ)
    (ω : I → ℝ) (o : I → Ticket) (d : ℕ) : Prop :=
  (∀ i ∈ u, (o i).Valid L (margin B) 200 ∧ (o i).Covers (ω i)) ∧
  (d:ℝ) + (∑ i ∈ u, (o i).charge L B θ) ≤
    (∑ i ∈ u, (z i).price L B θ) - m * reward B

omit [DecidableEq I] in
theorem Valid.prices {x y : I} {o : Out} {n : ℕ} (c : Control L B θ T k) (hB : 0 ≤ B)
    (hx : (z x).Bounded L (margin B) 200) (hy : (z y).Bounded L (margin B) 200)
    (h : Valid (z x) (z y) L B θ o n) :
    (n:ℝ) + (o.short.ticket o.mark).charge L B θ + (o.long.ticket none).charge L B θ ≤
      (z x).price L B θ + (z y).price L B θ - reward B := by
  linarith only [h.cost,hx.base hB c.tp,hy.base hB c.tp]

theorem Pairs.settle (h : Pairs z L B θ u m)
    (hz : ∀ i ∈ u, (z i).Bounded L (margin B) 200)
    (hw : ∀ ω, P ω → ∀ i ∈ u, (z i).Has (ω i)) :
    Game realAnswer P (Settled u z L B θ m) := by
  induction h generalizing P with
  | nil u =>
    apply Game.done (fun i => (z i).ticket none)
    intro ω hω
    constructor
    · exact fun i hi => ⟨(hz i hi).subticket (z i).refl (hz i hi).2.2 (by simp),
        (hw ω hω i hi).covers none⟩
    · simp [Span.ticket,Ticket.charge,Span.price]
  | @more u x y m hx hy hg _ ih =>
    obtain ⟨T,k,c,h₁,h₂⟩ := hg
    have hne := (mem_erase.mp hy).1
    have hy' := (mem_erase.mp hy).2
    have hg := pair c h₁ h₂ (Cuts.real x P) (Cuts.real y P) (.cmp y x hne)
      (by
        intro ω _
        simp only [realAnswer,decide_eq_true_eq,decide_eq_false_iff_not,not_lt]
        exact ⟨le_of_lt,fun h => h⟩)
      (fun ω h => ⟨hw ω h x hx,hw ω h y hy'⟩)
    apply hg.bind
    intro o n
    let v := (u.erase x).erase y
    have hv : v ⊆ u := (erase_subset _ _).trans (erase_subset _ _)
    let P' (ω : I → ℝ) := P ω ∧ Handles (z x) (z y) L B θ (ω x) (ω y) o n
    have htail := ih (P := P') (fun i hi => hz i (hv hi))
      (fun ω h i hi => hw ω h.1 i (hv hi))
    let glue (r : I → Ticket) (i : I) := if i = x then o.short.ticket o.mark
      else if i = y then o.long.ticket none else r i
    apply htail.ret (fun r _ => glue r)
    intro ω hω r d hr
    obtain ⟨hs,ha,hv'⟩ := hω.2
    have gx : glue r x = o.short.ticket o.mark := by simp [glue]
    have gy : glue r y = o.long.ticket none := by simp [glue,hne]
    have gr (i) (hi : i ∈ v) : glue r i = r i := by
      obtain ⟨h₁',hi'⟩ := mem_erase.mp hi
      simp only [glue,ite_eq_right h₁',ite_eq_right (mem_erase.mp hi').1]
    constructor
    · intro i hi
      by_cases ix : i = x
      · subst i
        rw [gx]
        exact ⟨(hz x hx).subticket hv'.inS hv'.minS hv'.ticket,hs.covers _⟩
      by_cases iy : i = y
      · subst i
        rw [gy]
        exact ⟨(hz y hy').subticket hv'.inA hv'.minA (by simp),ha.covers _⟩
      have hi' : i ∈ v := mem_erase.mpr ⟨iy,mem_erase.mpr ⟨ix,hi⟩⟩
      rw [gr i hi']
      exact hr.1 i hi'
    · have eq (F : I → ℝ) : ∑ i ∈ u, F i = F x + (F y + ∑ i ∈ v, F i) := by
        rw [← add_sum_erase _ F hx,← add_sum_erase _ F hy]
      have eq' : ∑ i ∈ v, (glue r i).charge L B θ = ∑ i ∈ v, (r i).charge L B θ :=
        sum_congr rfl (fun i hi => by rw [gr i hi])
      rw [eq,eq (fun i => (z i).price L B θ),gx,gy,eq',Nat.cast_add,Nat.cast_succ]
      have hprice := hv'.prices c c.bp.le (hz x hx) (hz y hy')
      have hh : (d:ℝ) + ∑ i ∈ v, (r i).charge L B θ ≤
          (∑ i ∈ v, (z i).price L B θ) - m * reward B := hr.2
      linarith only [hprice,hh]

end
end Sorting.Pooling.Pair
