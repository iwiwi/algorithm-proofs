module

public import Interval.CopyRisk

@[expose] public section

/-!
Apply the bulk charge across active frames. All three projections use
the same load, including the projection onto the new base of a frame.
The estimate bounds the allocation made by all patches of one pass,
before any obsolete nodes are reclaimed.
-/
namespace Interval.Retention

def plusViews (x y : Weights) : Weights := fun v => x v + y v

inductive Pass (n : Nat) : (limit : Nat) → Weights → (cost : Nat) → Prop
  | empty (limit : Nat) : Pass n limit (fun _ => 0) 0
  | more {m a b s t limit i j : Nat} {p : Pools} {x y : Weights} :
      PatchTree m a b p x i → m ≤ 2*n → a ≤ 2*s → s ≤ limit →
      2*t ≤ s → Pass n t y j → Pass n limit (plusViews x y) (i+j)

variable {m a b n limit i j : Nat} {x y : Weights} {s : Pools}

theorem Pass.project (h : Pass n limit x i) (v : View) :
    ∃ k, Batches n limit (x v) k := by
  induction h with
  | empty => exact ⟨0,.empty _⟩
  | more part size live cap drop _ ih =>
    obtain ⟨_,head⟩ := (part.projection v).1
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.add head size live cap drop tail⟩

theorem Pass.cost (h : Pass n limit x i) : i ≤ 512*allViews x := by
  induction h with
  | empty => exact Nat.zero_le _
  | more part _ _ _ _ _ ih =>
    have := part.charge
    unfold allViews plusViews at *
    omega

theorem pass_one_view (base : PatchTree m a b s x i)
    (size : m ≤ 2*n) (load : a ≤ 2*n) (frames : Pass n n y j)
    (v : View) : x v + y v ≤ 327680*n := by
  obtain ⟨_,head⟩ := (base.projection v).1
  obtain ⟨_,tail⟩ := frames.project v
  exact (terminals_linear head size load tail).2.1

/-- Three potentially unrelated maps, actual greedy output sets
and all temporary source splits in the bulk recurrence. -/
theorem bulk_pass_linear (base : PatchTree m a b s x i)
    (size : m ≤ 2*n) (load : a ≤ 2*n) (frames : Pass n n y j) :
    i+j ≤ 503316480*n := by
  have vx := pass_one_view base size load frames .current
  have vy := pass_one_view base size load frames .base
  have vz := pass_one_view base size load frames .prior
  have hi := base.charge
  have hj := frames.cost
  unfold allViews at hi hj
  omega

end Interval.Retention
