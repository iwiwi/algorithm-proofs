module

public import DynamicLIS.FastTree

@[expose] public section

/-! Selectively repairing normalized jump curves. On every level
only one child is visited. All untouched nodes have a uniform shift. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def repath (H : Nat) (s : Tree α β) (u : List α) (x : α) :
    Bundle α → Paid (Bundle α)
  | .nil c => .unit (.nil c)
  | .tip z c => .unit (.tip z c)
  | .fork z l r _ =>
    if x < z then
      let a := repath H s u x l
      let b := glue H s u z a.val r
      ⟨b.val,a.work+b.work+1⟩
    else
      let a := repath H s u x r
      let b := glue H s u z l a.val
      ⟨b.val,a.work+b.work+1⟩

theorem repath_shape (H : Nat) (s : Tree α β) (u : List α) (x : α) (v : Bundle α) :
    Mirror v (repath H s u x v).val := by
  induction v with
  | nil | tip => exact Mirror.refl _
  | fork _ _ _ _ il ir =>
    rw [repath]
    split
    · exact il.fork (Mirror.refl _)
    · exact (Mirror.refl _).fork ir

theorem repath_ok {s : Tree α β} {w t u : List α} {v : Bundle α} {x : α}
    (h : Ready s w t v) (d : Delta t u x) (hk : w ⊆ s.keys) (H : Nat) :
    Ready s w u (repath H s u x v).val ∧
    (repath H s u x v).work ≤ (rebaseRate H s.depth + 2)*v.depth + 1 := by
  induction h with
  | nil h =>
    exact ⟨.nil (h.shift (by simp [Uniform])),by simp [repath,Paid.unit,Bundle.depth]⟩
  | @tip z c h =>
    have he : Uniform t u [z] := by simp [Uniform,Nat.add_comm]
    exact ⟨.tip (h.shift he),by simp [repath,Paid.unit,Bundle.depth]⟩
  | @fork z l r _ p hl hr _ il ir =>
    have h₁ := Nat.mul_le_mul_left (rebaseRate H s.depth + 2) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (rebaseRate H s.depth + 2) (Nat.le_max_right l.depth r.depth)
    rw [repath,Bundle.depth,Nat.mul_add,Nat.mul_one]
    split
    · rename_i hx
      have hr' := hr.shift (d.above fun a ha => Std.lt_of_lt_of_le hx (p.2 a ha))
      have hp : Pivot z (repath H s u x l).val.keys r.keys := by
        rwa [(repath_shape _ _ _ _ _).keys]
      obtain ⟨hg,wg⟩ := glue_ok il.1 hr' hp hk H
      have := il.2
      exact ⟨hg,by dsimp only; omega⟩
    · rename_i hx
      have hl' := hl.shift (d.below fun a ha =>
        Std.le_trans (Std.le_of_lt (p.1 a ha)) (Std.not_lt.mp hx))
      have hp : Pivot z l.keys (repath H s u x r).val.keys := by
        rwa [(repath_shape _ _ _ _ _).keys]
      obtain ⟨hg,wg⟩ := glue_ok hl' ir.1 hp hk H
      have := ir.2
      exact ⟨hg,by dsimp only; omega⟩

end Jumps
end DynamicLIS
