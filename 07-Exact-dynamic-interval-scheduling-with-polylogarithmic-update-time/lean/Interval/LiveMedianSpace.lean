module

public import Interval.LiveSort

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- Building a spatial tree. The split buffer is consumed, with a
one-token hole for the pivot. Before the right call the parent holds
the already built left tree. -/
def selectTree : Nat → List (Token τ) → Proc (Tree τ)
  | 0,xs => ⟨.empty,.hold xs.length leaf⟩
  | _+1,[] => .pure .empty
  | d+1,i::is =>
    let xs := i::is
    let n := xs.length
    let a := bisect (n/2) xs
    let split := Trace.hold (2*n) (scanList xs ⋄ a.code)
    match a.value.2 with
    | [] => ⟨.empty,call split⟩
    | y::ys =>
      let l := selectTree d a.value.1
      let r := selectTree d ys
      ⟨Tree.fork y l.value r.value,call (split ⋄
        .hold (ys.length+1) l.code ⋄ .hold (a.value.1.length+1) r.code)⟩

theorem selectTree_ok (d : Nat) (xs : List (Token τ)) :
    Meets (selectTree d xs) (Tree.median d xs)
      (Tree.medianTicks d xs) (5*xs.length+1) := by
  induction d generalizing xs with
  | zero =>
    exact ⟨rfl,Nat.le_refl _,by simp only [selectTree,Trace.high,leaf]; omega⟩
  | succ d ih =>
    cases xs with
    | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
    | cons i is =>
      let xs := i::is
      let n := xs.length
      let k := n/2
      have len : 0 < n := Nat.succ_pos _
      have pos : (xs.drop k).length = n-k := List.length_drop
      have take : (xs.take k).length = k := by rw [List.length_take]; unfold k n; omega
      obtain ⟨e,t,h⟩ := bisect_ok k xs
      rw [selectTree,Tree.median,Tree.medianTicks,e]
      cases a : xs.drop k with
      | nil => rw [a,List.length_nil] at pos; unfold k at *; omega
      | cons y ys =>
        rw [a,List.length_cons] at pos
        obtain ⟨le,lt,lh⟩ := ih (xs.take k)
        obtain ⟨re,rt,rh⟩ := ih ys
        have total : (xs.take k).length + 1 + ys.length = n := by omega
        simp only [k,n,xs] at *
        simp only [le,re]
        refine ⟨rfl,?_,?_⟩
        · simp only [call_time,Trace.time,t,scan_time]
          rw [← Nat.add_assoc]
          exact Nat.add_le_add (by omega) (Nat.add_le_add lt rt)
        · simp only [call_high,Trace.high,scan_high]
          omega

end Eval
end Interval.Live
