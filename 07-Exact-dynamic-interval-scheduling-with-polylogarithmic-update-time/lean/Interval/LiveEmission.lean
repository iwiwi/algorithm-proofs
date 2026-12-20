module

public import Interval.LiveDeciding

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

/-- The right call writes its commands first. They stay live during
the left call. The input tail is owned and charged by the caller. -/
def commands (test : Decider τ) : Nat → Point τ → Point τ → Commands τ → Proc (Batch τ)
  | 0,_,_,tail => .pure ⟨tail,0,1⟩
  | n+1,x,y,tail =>
    let t := test x y
    let cost := 1+t.code.time
    match t.value with
    | .use c => ⟨⟨(x,c)::tail,1,cost⟩,call (t.code ⋄ .hold 1 .done)⟩
    | .cut k =>
      let r := commands test n k y tail
      let l := commands test n x k.prev r.value.actions
      ⟨⟨l.value.actions,l.value.leaves+r.value.leaves,cost+l.value.time+r.value.time⟩,
        call (t.code ⋄ r.code ⋄ .hold r.value.leaves l.code)⟩

variable {f : Decider τ} {test : DecideAt τ} {ticks : Tick.Price τ}

theorem commands_ok (run : Decides f test ticks) (n : Nat) (x y : Point τ)
    (tail : Commands τ) :
    let z := emit test ticks n x y tail
    Exact (commands f n x y tail) z z.time (n+1+z.leaves) ∧
      z.actions.length = tail.length+z.leaves := by
  induction n generalizing x y tail with
  | zero => exact ⟨⟨rfl,rfl,Nat.le_refl _⟩,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := run x y
    simp only [commands,emit,a,b]
    cases test x y with
    | use cmd =>
      exact ⟨⟨rfl,by simp [call_time,Trace.time,b],
        by simp only [call_high,Trace.high]; omega⟩,rfl⟩
    | cut k =>
      obtain ⟨⟨rv,rt,rh⟩,rr⟩ := ih k y tail
      obtain ⟨⟨lv,lt,lh⟩,lr⟩ := ih x k.prev (emit test ticks n k y tail).actions
      simp only [rv,lv]
      exact ⟨⟨rfl,by simp only [call_time,Trace.time,b,rt,lt]; omega,
        by simp only [call_high,Trace.high]; omega⟩,by omega⟩

def sending (a : Point τ) : Rope τ → Commands τ → Proc (Batch τ)
  | .run v,tail => ⟨⟨(a,say v)::tail,1,1⟩,.hold 1 leaf⟩
  | .node _ _ _ k l r,tail =>
    let right := sending k r tail
    let left := sending a l right.value.actions
    ⟨⟨left.value.actions,left.value.leaves+right.value.leaves,1+left.value.time+right.value.time⟩,
      call (right.code ⋄ .hold right.value.leaves left.code)⟩

theorem sending_ok (a : Point τ) (t : Rope τ) (tail : Commands τ) :
    let z := send a t tail
    Exact (sending a t tail) z z.time (z.time+z.leaves) ∧
      z.actions.length = tail.length+z.leaves ∧ z.leaves ≤ z.time := by
  induction t generalizing a tail with
  | run => exact ⟨⟨rfl,rfl,Nat.le_refl _⟩,rfl,Nat.le_refl _⟩
  | node _ _ _ k l r il ir =>
    obtain ⟨⟨rv,rt,rh⟩,rr,rp⟩ := ir k tail
    obtain ⟨⟨lv,lt,lh⟩,lr,lp⟩ := il a (send k r tail).actions
    simp only [sending,send,rv,lv]
    exact ⟨⟨rfl,by simp only [call_time,Trace.time,rt,lt]; omega,
      by simp only [call_high,Trace.high]; omega⟩,by omega,by omega⟩

end Eval
end Interval.Live
