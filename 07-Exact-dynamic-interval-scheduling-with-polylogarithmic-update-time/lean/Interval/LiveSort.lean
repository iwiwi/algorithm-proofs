module

import all Init.Data.List.Sort.Basic
public import Interval.LiveVectors

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

variable {α : Type}

/-- The input buffer is owned by this call. Upon splitting, the
parent buffer dies before either child runs. Only a sibling buffer
survives through a recursive call. -/
def sorting (cmp : α → α → Bool) : Nat → List α → Proc (List α)
  | 0,xs => ⟨xs,.hold xs.length leaf⟩
  | _+1,[] => .pure []
  | _+1,[x] => ⟨[x],.hold 1 leaf⟩
  | d+1,x::y::ys =>
    let xs := x::y::ys
    let n := xs.length
    let s := bisect ((n+1)/2) xs
    let l := sorting cmp d s.value.1
    let r := sorting cmp d s.value.2
    let z := weave cmp l.value r.value
    ⟨z.value,call (.hold (2*n) (scanList xs ⋄ s.code) ⋄
      .hold s.value.2.length l.code ⋄ .hold s.value.1.length r.code ⋄
      .hold (2*n) z.code)⟩

theorem sort_split (cmp : α → α → Bool) (x y : α) (ys : List α) :
    let xs := x::y::ys
    let k := (xs.length+1)/2
    xs.mergeSort cmp =
      ((xs.take k).mergeSort cmp).merge ((xs.drop k).mergeSort cmp) cmp := by
  dsimp only
  rw [List.mergeSort.eq_3]
  simp only [List.MergeSort.Internal.splitInTwo_fst,
    List.MergeSort.Internal.splitInTwo_snd]

theorem sorting_ok (cmp : α → α → Bool) (d : Nat) (xs : List α)
    (h : xs.length ≤ d) :
    Meets (sorting cmp d xs) (xs.mergeSort cmp)
      (Meter.sortTicks xs.length) (5*xs.length+1) := by
  induction d generalizing xs with
  | zero =>
    have z : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    simp only [sorting,List.mergeSort,List.length_nil]
    exact ⟨rfl,by rw [Meter.sortTicks]; simp [Trace.time],by simp [Trace.high]⟩
  | succ d ih =>
    match xs with
    | [] => exact ⟨by simp [sorting,Proc.pure],by simp [sorting,Proc.pure,Meter.sortTicks],
        by simp [sorting,Proc.pure]⟩
    | [x] => exact ⟨by simp [sorting],by simp [sorting,Trace.time,Meter.sortTicks],
        by simp [sorting,Trace.high]⟩
    | x::y::ys =>
      let xs := x::y::ys
      let n := xs.length
      let k := (n+1)/2
      have pos : 2 ≤ n := by simp [n,xs]
      have len : n ≤ d+1 := h
      have a : (xs.take k).length = (n+1)/2 := by rw [List.length_take]; unfold k n at *; omega
      have b : (xs.drop k).length = n/2 := by rw [List.length_drop]; unfold k n at *; omega
      obtain ⟨se,st,sh⟩ := bisect_ok k xs
      obtain ⟨le,lt,lh⟩ := ih (xs.take k) (by omega)
      obtain ⟨re,rt,rh⟩ := ih (xs.drop k) (by omega)
      obtain ⟨ze,zt,zh⟩ := weave_ok cmp ((xs.take k).mergeSort cmp) ((xs.drop k).mergeSort cmp)
      have eq := sort_split cmp x y ys
      rw [sorting]
      change Meets ⟨_,_⟩ (xs.mergeSort cmp) (Meter.sortTicks n) (5*n+1)
      rw [se]
      simp only [le,re]
      refine ⟨ze.trans eq.symm,?_,?_⟩
      · rw [Meter.sortTicks,ite_eq_right (by omega)]
        simp only [call_time,Trace.time,scan_time,zt,List.length_mergeSort,a,b] at *
        simp only [k,n,xs] at *
        omega
      · simp only [call_high,Trace.high,scan_high,List.length_mergeSort,a,b] at *
        simp only [k,n,xs] at *
        omega

def ordered (xs : Pool τ.T) :=
  sorting (fun i j => decide (finish i ≤ finish j)) xs.length xs

theorem ordered_ok (xs : Pool τ.T) :
    Meets (ordered xs) (arrange xs) (Meter.sortTicks xs.length) (5*xs.length+1) :=
  sorting_ok _ _ _ (Nat.le_refl _)

end Eval
end Interval.Live
