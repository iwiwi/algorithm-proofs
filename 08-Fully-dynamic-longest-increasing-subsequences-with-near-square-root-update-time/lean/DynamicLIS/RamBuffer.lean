module

public import DynamicLIS.SquareService

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

theorem Buffer.view_reset (B : Buffer K) : B.reset.view=B.view.clear := rfl

theorem Buffer.view_push (B : Buffer K) (r w : Ref K) :
    (B.push r w).view=B.view.push r w := by
  have hb := B.cut
  unfold push
  split
  · simp only [view,Heap.push,Heap.mk.injEq,true_and]
    funext i
    simp only [read,Array.getElem?_set]
    by_cases he : B.used = i <;> simp [he, eq_comm (a := i)]
  · have he : B.used=B.cells.size := by omega
    simp only [view,Heap.push,Heap.mk.injEq,true_and]
    funext i
    simp only [read,Array.getElem?_push,he]
    split <;> rfl

theorem Buffer.writes (B : Buffer K) (r w : Ref K) :
    (B.push r w).used=B.used+1 ∧ (B.push r w).cells.size=max B.cells.size (B.used+1) := by
  have hb := B.cut
  unfold push
  split <;> simp only [Array.size_set,Array.size_push,true_and] <;> omega

theorem Buffer.fixed (B : Buffer K) (r w : Ref K) (h : (B.push r w).cells.size=B.cells.size) :
    ∃ i : B.used<B.cells.size,(B.push r w).cells=B.cells.set B.used (r,w) i := by
  have := (B.writes r w).2
  have hi : B.used<B.cells.size := by omega
  exact ⟨hi,by rw [push,dite_eq_left hi]⟩

end DynamicLIS.Square.RAM
