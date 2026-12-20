module

public import Interval.LiveReviseEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

def moving (w : Params) (z : Fence τ) :
    Path → Tree τ → Book τ → Spine τ → Proc (Packet (Book τ))
  | [],t,u,s =>
    let a := enumerate u.bag
    let b := construct w z t a.value s
    ⟨b.value,a.code ⋄ b.code⟩
  | true::a,.node _ x l _,u,s =>
    let b := moving w z a l u.left s.left
    ⟨⟨.fork x u.top.table b.value.out u.right,1+b.value.heap⟩,call b.code⟩
  | false::a,.node _ x _ r,u,s =>
    let b := moving w (some x) a r u.right s.right
    ⟨⟨.fork x u.top.table u.left b.value.out,1+b.value.heap⟩,call b.code⟩
  | _::_,.empty,u,_ => .pure ⟨u,1⟩

theorem moving_ok {h : Nat} (w : Params) (z : Fence τ) (a : Path)
    (t : Tree τ) (u : Book τ) (s : Spine τ) (valid : Counted h u.bag) :
    Done w (moving w z a t u s) (relocate w z a t u s) h := by
  induction a generalizing z t u s with
  | nil =>
    obtain ⟨e,tick,space⟩ := enumerate_ok valid
    obtain ⟨v,tm,sh⟩ := construct_ok w z t u.bag.jobs s
    simp only [moving,relocate,e]
    exact ⟨v,by simp only [Trace.time,tick]; omega,
      by simp only [Trace.high,localSpace] at *; omega⟩
  | cons dir a ih =>
    cases t with
    | empty =>
      cases dir <;> exact ⟨rfl,Nat.le_refl _,by simp [moving,relocate,Proc.pure,localSpace]; omega⟩
    | node _ x l r =>
      cases dir with
      | true =>
        obtain ⟨e,tick,space⟩ := ih z l u.left s.left valid.left
        simp only [moving,relocate,e]
        exact ⟨rfl,by simp only [call_time]; omega,
          by simp only [call_high,localSpace] at *; omega⟩
      | false =>
        obtain ⟨e,tick,space⟩ := ih (some x) r u.right s.right valid.right
        simp only [moving,relocate,e]
        exact ⟨rfl,by simp only [call_time]; omega,
          by simp only [call_high,localSpace] at *; omega⟩

def sweeping : Tree τ → Book τ → Spine τ → Proc (Sweep τ)
  | .empty,u,s =>
    match u.bag with
    | .one i => .pure ⟨.single i,1⟩
    | _ => .pure ⟨reuse s,1⟩
  | .node _ x l r,u,s =>
    if u.bag.count = 0 then .pure ⟨reuse s,1⟩
    else
      let a := sweeping l u.left s.left
      let b := sweeping r u.right s.right
      let y := copying u.top.table s.top
      ⟨⟨.fork x y.value.page a.value.patch b.value.patch,
        1+a.value.cost+b.value.cost+y.value.work⟩,call (a.code ⋄ b.code ⋄ y.code)⟩

theorem sweeping_ok (t : Tree τ) (u : Book τ) (s : Spine τ) :
    let z := sweep t u s
    Exact (sweeping t u s) z z.cost (3*z.cost) := by
  induction t generalizing u s with
  | empty =>
    rw [sweep,sweeping]
    cases u.bag <;> exact ⟨rfl,rfl,show 1 ≤ 3 by decide⟩
  | node _ x l r il ir =>
    rw [sweep,sweeping]
    split
    · exact ⟨rfl,rfl,show 1 ≤ 3 by decide⟩
    · obtain ⟨a,b,c⟩ := il u.left s.left
      obtain ⟨e,f,g⟩ := ir u.right s.right
      obtain ⟨v,t,h⟩ := copying_ok u.top.table s.top
      simp only [a,e,v]
      exact ⟨rfl,by simp only [call_time,Trace.time,b,f,t,Nat.add_assoc],
        by simp only [call_high,Trace.high]; omega⟩

end Eval
end Interval.Live
