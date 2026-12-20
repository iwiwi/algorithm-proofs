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

abbrev Cell (K : Type) := Ref K × Ref K

def nullCell : Cell K := (.num 0,.num 0)

/-- A finite array with a cut separating the allocated prefix and
the remaining slots. Reset never touches array data. -/
structure Buffer (K : Type) where
  cells : Array (Cell K)
  used : Nat
  cut : used≤cells.size

def Buffer.read (B : Buffer K) (i : Nat) := B.cells[i]?.getD nullCell
def Buffer.view (B : Buffer K) : Heap K := ⟨B.used,B.read⟩

def Buffer.reset (B : Buffer K) : Buffer K := ⟨B.cells,0,Nat.zero_le _⟩

/-- The second branch supports experiments with a shorter initial
array. The fixed-size execution will be proved never to use it. -/
def Buffer.push (B : Buffer K) (r w : Ref K) : Buffer K :=
  if h : B.used<B.cells.size then
    ⟨B.cells.set B.used (r,w) h,B.used+1,by rw [Array.size_set];exact h⟩
  else
    ⟨B.cells.push (r,w),B.used+1,by rw [Array.size_push];exact Nat.succ_le_succ B.cut⟩

def Buffer.zero (cap : Nat) : Buffer K :=
  ⟨Array.replicate cap nullCell,0,Nat.zero_le _⟩

theorem Buffer.view_zero (cap : Nat) :
    (Buffer.zero (K:=K) cap).view=Region.fresh.heap := by
  simp only [zero,view,Region.fresh,Heap.mk.injEq,true_and]
  funext i
  simp only [read,Array.getElem?_replicate]
  split <;> rfl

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
