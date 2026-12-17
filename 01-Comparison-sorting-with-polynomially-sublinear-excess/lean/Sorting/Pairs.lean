module

public import Sorting.Targets

@[expose] public section

/-!
# Applying savings to disjoint pairs in a population
-/

namespace Sorting
noncomputable section
open Finset

def Span.Bounded (s : Span) (L b : ℝ) (p : ℕ) : Prop :=
  0 ≤ s.lo ∧ s.hi ≤ L ∧ L*b^p ≤ s.len

def Span.price (s : Span) (L B θ : ℝ) := lg s.len + B*(L/s.len)^θ

theorem Span.Bounded.len_le {s : Span} {L b : ℝ} {p : ℕ} (h : s.Bounded L b p) :
    s.len ≤ L := sub_le_self _ h.1 |>.trans h.2.1

theorem Span.Bounded.base {s : Span} {L B b θ : ℝ} {p : ℕ} (h : s.Bounded L b p)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) : lg s.len + B ≤ s.price L B θ := by
  have hl : 1 ≤ L/s.len := (le_div_iff₀ s.pos).mpr (by rw [one_mul];exact h.len_le)
  exact add_le_add_right (le_mul_of_one_le_right hB (Real.one_le_rpow hl hθ)) _

theorem Span.Bounded.subticket {s s' : Span} {L b : ℝ} {p : ℕ} (h : s.Bounded L b p)
    (hs : s'.Inside s) (hl : L*b^p ≤ s'.len) {m : Option ℕ}
    (hm : ∀ k, m = some k → s'.len = (1-b)*2^k) : (s'.ticket m).Valid L b p :=
  ⟨h.1.trans hs.1,by rw [Span.ticket];dsimp;rw [Span.end_eq];exact hs.2.trans h.2.1,hl,hm⟩

def Ticket.Covers (z : Ticket) (x : ℝ) : Prop := z.lo ≤ x ∧ x ≤ z.lo + z.len

theorem Span.Has.covers {s : Span} {x : ℝ} (h : s.Has x) (m : Option ℕ) :
    (s.ticket m).Covers x := by simpa [Ticket.Covers,Span.ticket] using! h

namespace Match

variable {I : Type} [DecidableEq I] {z : I → Span} {u : Finset I} {a b L B T θ : ℝ}
  {k p m : ℕ} {P : (I → ℝ) → Prop}

/-- A matching witnessed by removing disjoint endpoints one pair at a time. -/
inductive Pairs (z : I → Span) (T b : ℝ) : Finset I → ℕ → Prop where
  | nil (u : Finset I) : Pairs z T b u 0
  | more {u : Finset I} {x y : I} {m : ℕ} :
    x ∈ u → y ∈ u.erase x →
    Aligned (z x) (z y) T b → Aligned (z x).rev (z y).rev T b →
    Pairs z T b ((u.erase x).erase y) m → Pairs z T b u (m+1)

def Settled (u : Finset I) (z : I → Span) (L B b θ : ℝ) (p m : ℕ)
    (ω : I → ℝ) (o : I → Ticket) (d : ℕ) : Prop :=
  (∀ i ∈ u, (o i).Valid L b p ∧ (o i).Covers (ω i)) ∧
  (d:ℝ) + (∑ i ∈ u, (o i).charge L B θ) ≤
    (∑ i ∈ u, (z i).price L B θ) - m * (b/4)

omit [DecidableEq I] in
theorem Valid.prices {x y : I} {o : Out} {n : ℕ} (c : Control L B b θ T k p) (hB : 0 ≤ B)
    (hx : (z x).Bounded L b p) (hy : (z y).Bounded L b p)
    (h : Valid (z x) (z y) L B b θ p o n) :
    (n:ℝ) + (o.short.ticket o.mark).charge L B θ + (o.long.ticket none).charge L B θ ≤
      (z x).price L B θ + (z y).price L B θ - b/4 := by
  linarith only [h.cost,hx.base hB c.nnθ,hy.base hB c.nnθ]

theorem Pairs.settle (h : Pairs z T b u m) (c : Control L B b θ T k p) (hB : 0 ≤ B)
    (hz : ∀ i ∈ u, (z i).Bounded L b p)
    (hw : ∀ ω, P ω → ∀ i ∈ u, (z i).Has (ω i)) :
    Game realAnswer P (Settled u z L B b θ p m) := by
  induction h generalizing P with
  | nil u =>
    apply Game.done (fun i => (z i).ticket none)
    intro ω hω
    constructor
    · exact fun i hi => ⟨(hz i hi).subticket (z i).refl (hz i hi).2.2 (by simp),
        (hw ω hω i hi).covers none⟩
    · simp [Span.ticket,Ticket.charge,Span.price]
  | @more u x y m hx hy h₁ h₂ _ ih =>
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
    let P' (ω : I → ℝ) := P ω ∧ Handles (z x) (z y) L B b θ p (ω x) (ω y) o n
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
      have hprice := hv'.prices c hB (hz x hx) (hz y hy')
      have hh : (d:ℝ) + ∑ i ∈ v, (r i).charge L B θ ≤
          (∑ i ∈ v, (z i).price L B θ) - m * (b/4) := hr.2
      linarith only [hprice,hh]

end Match
end
end Sorting
