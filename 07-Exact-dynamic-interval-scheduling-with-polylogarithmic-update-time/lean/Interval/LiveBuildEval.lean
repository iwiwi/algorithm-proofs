module

public import Interval.LivePageEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- Only an output and the counter used by the allocation trigger
need travel up the actual recursion. -/
structure Packet (α : Type) where
  out : α
  heap : Nat

def partition (x : Token τ) : Pool τ.T → Proc (Pool τ.T × Pool τ.T)
  | [] => .pure ([],[])
  | i::is =>
    let t := partition x is
    let pair := if leftOf x i then (i::t.value.1,t.value.2) else (t.value.1,i::t.value.2)
    ⟨pair,call t.code⟩

theorem partition_ok (x : Token τ) (xs : Pool τ.T) :
    Exact (partition x xs) (lower x xs,upper x xs) (xs.length+1) (xs.length+1) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons i xs ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [partition,a,List.length_cons]
    refine ⟨?_,by simp only [call_time,b]; omega,by simp only [call_high]; omega⟩
    cases e : leftOf x i <;> simp [lower,upper,e]

def localSpace (w : Params) (heap scratch : Nat) := fuel w+1+3*heap+scratch

/-- A split holds input and both outputs. Then the input dies and
only the right list is saved across the left recursive call. -/
def construct (w : Params) (z : Fence τ) :
    Tree τ → Pool τ.T → Spine τ → Proc (Packet (Book τ))
  | _,[],s => .pure ⟨reuse s,1⟩
  | .empty,i::_,_ => ⟨⟨.single i,1⟩,.hold 1 leaf⟩
  | .node _ x l r,i::is,s =>
    let xs := i::is
    let d := partition x xs
    let a := construct w z l d.value.1 s.left
    let b := construct w (some x) r d.value.2 s.right
    let top := high (combineStarts x a.value.out b.value.out)
    let v := make w (bound z) s.top a.value.out.top b.value.out.top top.value
    ⟨⟨.fork x v.value.page a.value.out b.value.out,1+a.value.heap+b.value.heap+v.value.heap⟩,
      call (.hold (2*xs.length) d.code ⋄ .hold d.value.2.length a.code ⋄ b.code ⋄
        top.code ⋄ v.code)⟩

abbrev Done (w : Params) (m : Proc (Packet (Book τ))) (v : Construction τ) (h : Nat := 0) :=
  Meets m ⟨v.patch,v.heap⟩ v.work (localSpace w v.heap v.temp+h)

theorem construct_ok (w : Params) (z : Fence τ) (t : Tree τ) (xs : Pool τ.T) (s : Spine τ) :
    Done w (construct w z t xs s) (build w z t xs s) := by
  induction t generalizing z xs s with
  | empty =>
    cases xs <;> exact ⟨rfl,Nat.le_refl _,
      by simp [construct,build,Proc.pure,Trace.high,localSpace]⟩
  | node m x l r il ir =>
    cases xs with
    | nil => exact ⟨rfl,Nat.le_refl _,by simp [construct,build,Proc.pure,localSpace]⟩
    | cons i is =>
      obtain ⟨d,dt,dh⟩ := partition_ok x (i::is)
      let a := build w z l (lower x (i::is)) s.left
      let b := build w (some x) r (upper x (i::is)) s.right
      obtain ⟨ea,ta,ha⟩ := il z (lower x (i::is)) s.left
      obtain ⟨eb,tb,hb⟩ := ir (some x) (upper x (i::is)) s.right
      obtain ⟨e,t,h⟩ := high_ok (combineStarts x a.patch b.patch)
      obtain ⟨v,vt,vh⟩ := make_ok w (bound z) s.top a.patch.top b.patch.top
        (combineStarts x a.patch b.patch).tall
      simp only [a,b] at e t h v vt vh
      simp only [construct,build,d,ea,eb,e,v]
      refine ⟨rfl,?_,?_⟩
      · simp only [call_time,Trace.time,dt,t,vt,List.length_cons]
        omega
      · simp only [localSpace,call_high,Trace.high] at *
        omega

end Eval
end Interval.Live
