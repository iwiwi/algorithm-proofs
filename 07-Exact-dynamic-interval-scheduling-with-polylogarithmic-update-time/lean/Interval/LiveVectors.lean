module

public import Interval.LiveSlots

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/- Fixed-capacity output buffers are charged by the caller.
These loops return a fresh copy even in the identity cases. -/
variable {α : Type}

def duplicate (xs : List α) : Proc (List α) := ⟨xs,call (scanList xs)⟩

def bisect : Nat → List α → Proc (List α × List α)
  | 0,xs =>
    let y := duplicate xs
    ⟨([],y.value),y.code⟩
  | _+1,[] => .pure ([],[])
  | d+1,x::xs =>
    let z := bisect d xs
    ⟨(x::z.value.1,z.value.2),call z.code⟩

theorem bisect_ok (d : Nat) (xs : List α) :
    Exact (bisect d xs) (xs.take d,xs.drop d) (1+xs.length) (1+xs.length) := by
  induction d generalizing xs with
  | zero =>
    simp only [bisect,duplicate,List.take_zero,List.drop_zero]
    exact ⟨rfl,by simp,by simp⟩
  | succ d ih =>
    cases xs with
    | nil => exact ⟨by simp [bisect,Proc.pure],rfl,Nat.le_refl _⟩
    | cons x xs =>
      obtain ⟨e,t,h⟩ := ih xs
      simp only [bisect,e,List.take_succ_cons,List.drop_succ_cons,List.length_cons]
      exact ⟨rfl,by rw [call_time,t]; omega,by rw [call_high]; omega⟩

def weave (cmp : α → α → Bool) : List α → List α → Proc (List α)
  | [],ys => duplicate ys
  | xs,[] => duplicate xs
  | x::xs,y::ys =>
    if cmp x y then
      let z := weave cmp xs (y::ys)
      ⟨x::z.value,call z.code⟩
    else
      let z := weave cmp (x::xs) ys
      ⟨y::z.value,call z.code⟩
termination_by xs ys => xs.length+ys.length
decreasing_by all_goals simp <;> omega

theorem weave_ok (cmp : α → α → Bool) (xs ys : List α) :
    Exact (weave cmp xs ys) (xs.merge ys cmp)
      (1+xs.length+ys.length) (1+xs.length+ys.length) := by
  induction xs generalizing ys with
  | nil =>
    simp only [weave,duplicate,List.nil_merge,List.length_nil]
    exact ⟨rfl,by simp,by simp⟩
  | cons x xs ix =>
    induction ys with
    | nil =>
      simp only [weave,duplicate,List.merge_right,List.length_nil]
      exact ⟨rfl,by simp,by simp⟩
    | cons y ys iy =>
      rw [weave,List.cons_merge_cons]
      split
      · obtain ⟨a,b,c⟩ := ix (y::ys)
        simp only [a,List.length_cons] at *
        exact ⟨rfl,by simp only [call_time,b]; omega,by simp only [call_high]; omega⟩
      · obtain ⟨a,b,c⟩ := iy
        simp only [a,List.length_cons] at *
        exact ⟨rfl,by simp only [call_time,b]; omega,by simp only [call_high]; omega⟩

end Eval
end Interval.Live
