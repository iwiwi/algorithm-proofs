module

public import Interval.LiveFrameEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

def pushing (w : Params) (t : Tree τ) (r : Nat)
    (xs : Pool τ.T) (s : Frames τ) : Proc (Packet (Frames τ)) :=
  let z := construct w none t xs (current s)
  ⟨⟨⟨r,z.value.out⟩::s,1+z.value.heap⟩,call z.code⟩

theorem pushing_ok (w : Params) (t : Tree τ) (r : Nat) (xs : Pool τ.T)
    (s : Frames τ) (h : Nat) :
    FramesDone w (pushing w t r xs s) (push w t r xs s) h := by
  obtain ⟨e,y,c⟩ := construct_ok w none t xs (current s)
  simp only [pushing,push,e]
  exact ⟨rfl,by simp only [call_time]; omega,
    by simp only [call_high,localSpace] at *; omega⟩

/-- A collision consumes the old input and the owner's list.
The recursive call is in tail position. -/
def carrying (w : Params) (t : Tree τ) (r : Nat)
    (xs : Pool τ.T) : Frames τ → Proc (Packet (Frames τ))
  | [] => pushing w t r xs []
  | b::bs =>
    if b.rank = r then
      let a := enumerate b.patch.bag
      let z := carrying w t (r+1) (xs++a.value) bs
      ⟨z.value,call (.hold xs.length a.code ⋄
        .hold (2*xs.length+a.value.length) (scanList xs)) ⋄ z.code⟩
    else pushing w t r xs (b::bs)

theorem carrying_ok {h : Nat} (w : Params) (t : Tree τ) (r : Nat)
    (xs : Pool τ.T) (s : Frames τ) (ok : inventory h s) :
    FramesDone w (carrying w t r xs s) (carry w t r xs s) h := by
  induction s generalizing xs r with
  | nil => exact pushing_ok ..
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := ok
    rw [carrying,carry]
    split
    · obtain ⟨a,bill,tmp⟩ := enumerate_ok head
      obtain ⟨e,y,z⟩ := ih (r+1) (xs++b.items) tail
      simp only [Frame.items] at e y z
      simp only [a,Frame.items,head.length]
      exact ⟨e,by simp only [Trace.time,call_time,bill,scan_time]; omega,
        by simp only [call_high,Trace.high,scan_high,localSpace,fuel] at *; omega⟩
    · exact pushing_ok ..

def completing (w : Params) (t : Tree τ) (slots : Slots τ)
    (xs : Pool τ.T) (v : Proc (Packet (Frames τ))) : Proc (Packet (Core τ)) :=
  let a := carrying w t 0 xs v.value.out
  ⟨⟨⟨t,a.value.out,slots⟩,v.value.heap+a.value.heap⟩,v.code ⋄ a.code⟩

abbrev Finished (w : Params) (p : Proc (Packet (Core τ))) (v : Transaction τ) (h : Nat) :=
  Meets p ⟨v.core,v.heap⟩ v.work (localSpace w v.heap v.temp+h)

theorem completing_ok {w : Params} (t : Tree τ) (slots : Slots τ) (xs : Pool τ.T)
    {h : Nat} {p : Proc (Packet (Frames τ))} {v : Update τ}
    (input : FramesDone w p v h) (ok : inventory h v.frames) :
    Finished w (completing w t slots xs p) (finishStage w t slots xs v 0) h := by
  obtain ⟨a,b,c⟩ := input
  obtain ⟨e,y,z⟩ := carrying_ok w t 0 xs v.frames ok
  simp only [completing,a,e,finishStage]
  exact ⟨rfl,by simp only [Trace.time]; omega,
    by simp only [Trace.high,localSpace] at *; omega⟩

end Eval
end Interval.Live
