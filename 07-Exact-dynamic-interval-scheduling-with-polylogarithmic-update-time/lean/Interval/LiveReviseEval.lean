module

public import Interval.LiveBuildEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

abbrev Revision (τ : Domain) := Packet (Book τ × Point τ)

def rejoin (w : Params) (z : Fence τ) (x : Token τ) (old : Book τ) (s : Spine τ)
    (l r : Book τ) (y : Point τ) (size : Nat) : Proc (Revision τ) :=
  let top := high (combineStarts x l r)
  let page := change w (bound z) old.top.table s.top l.top r.top y top.value
  ⟨⟨(.fork x page.value.page l r,y),1+size+page.value.heap⟩,top.code ⋄ page.code⟩

def revising (w : Params) (z : Fence τ) (i : Job τ.T) :
    Tree τ → Book τ → Spine τ → Proc (Revision τ)
  | .empty,_,_ => .pure ⟨(reuse .empty,.center i.r),1⟩
  | .node _ x l r,u,s =>
    if leftOf x i then
      let a := revising w z i l u.left s.left
      let y := inspectFace u.right.top a.value.out.2
      let v := rejoin w z x u s a.value.out.1 u.right y.value.last a.value.heap
      ⟨v.value,call (a.code ⋄ y.code ⋄ v.code)⟩
    else
      let b := revising w (some x) i r u.right s.right
      let v := rejoin w z x u s u.left b.value.out.1 b.value.out.2 b.value.heap
      ⟨v.value,call (b.code ⋄ v.code)⟩

abbrev Repaired (w : Params) (m : Proc (Revision τ)) (v : Changed τ) :=
  Exact m ⟨(v.patch,v.terminal),v.heap⟩ v.work (localSpace w v.heap 0)

theorem rejoin_ok (w : Params) (z : Fence τ) (x : Token τ) (old : Book τ) (s : Spine τ)
    (l r : Book τ) (y : Point τ) (cost size extra : Nat) :
    let j := rejoin w z x old s l r y size
    let v := recombine w z x old s l r y cost size extra
    j.value = ⟨(v.patch,v.terminal),v.heap⟩ ∧
      1+extra+j.code.time+cost = v.work ∧
      1+localSpace w size 0 ≤ localSpace w v.heap 0 ∧
      1+j.code.high ≤ localSpace w v.heap 0 := by
  obtain ⟨e,t,h⟩ := high_ok (combineStarts x l r)
  obtain ⟨a,b,c⟩ := change_ok w (bound z) old.top.table s.top l.top r.top y (combineStarts x l r).tall
  simp only [rejoin,recombine,e,a,Trace.time,t,b,Trace.high,localSpace]
  exact ⟨trivial,by omega,by omega,by omega⟩

theorem revising_ok (w : Params) (z : Fence τ) (i : Job τ.T)
    (t : Tree τ) (u : Book τ) (s : Spine τ) :
    Repaired w (revising w z i t u s) (revise w z i t u s) := by
  induction t generalizing z u s with
  | empty => exact ⟨rfl,rfl,by simp [revising,revise,Proc.pure,localSpace]⟩
  | node _ x l r il ir =>
    rw [revising,revise]
    split
    · let a := revise w z i l u.left s.left
      let y := u.right.top.read a.terminal
      obtain ⟨e,t,h⟩ := il z u.left s.left
      obtain ⟨v,g,k⟩ := face_ok u.right.top a.terminal
      obtain ⟨eq,cost,stack,peak⟩ := rejoin_ok w z x u s a.patch u.right y.last a.work a.heap
        (u.right.top.ticks a.terminal)
      simp only [y,a] at v g k eq cost stack peak
      simp only [e,v]
      exact ⟨eq,by simp only [call_time,Trace.time,t,g]; omega,
        by simp only [call_high,Trace.high]; omega⟩
    · let b := revise w (some x) i r u.right s.right
      obtain ⟨e,t,h⟩ := ir (some x) u.right s.right
      obtain ⟨eq,cost,stack,peak⟩ := rejoin_ok w z x u s u.left b.patch b.terminal b.work b.heap 0
      simp only [b] at eq cost stack peak
      simp only [e]
      exact ⟨eq,by simp only [call_time,Trace.time,t]; omega,
        by simp only [call_high,Trace.high]; omega⟩

end Eval
end Interval.Live
