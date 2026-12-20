module

public import Interval.PhysCarry

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

/-- The only non-host pointer stored by the scheduler is stack. -/
structure Control (τ : Domain) where
  tree : Tree τ
  stack : Ptr τ
  slots : Slots τ

def host (c : Control τ) := vertices c.tree + nodes c.slots

structure Represents (n : Nat) (h : Heap τ) (q : Control τ) (s : Core τ) : Prop where
  tree : q.tree = s.tree
  slots : q.slots = s.slots
  root : NamesF h q.stack s.frames
  boards : Boards n s.tree s.frames

abbrev Operation (τ : Domain) := Op τ (Packet (Control τ))

structure Runs (B n : Nat) (h : Heap τ) (q : Operation τ)
    (e : Proc (Packet (Core τ))) : Prop where
  grow : Grows B h q.mem (5*e.value.heap)
  out : Represents n q.mem q.value.out e.value.out
  heap : q.value.heap = e.value.heap
  code : q.code = e.code

structure Executes (B n : Nat) (h : Heap τ) (q : Operation τ)
    (v : Transaction τ) : Prop where
  grow : Grows B h q.mem (5*v.heap)
  out : Represents n q.mem q.value.out v.core
  heap : q.value.heap = v.heap

variable {B n : Nat} {h : Heap τ} {p : Control τ} {s : Core τ} {w : Params}
  {t : Tree τ} {v : Transaction τ} {q : Operation τ} {e : Proc (Packet (Core τ))}

theorem Represents.host (a : Represents n h p s) : Phys.host p = outsideCore s := by
  simp only [Phys.host,outsideCore,a.tree,a.slots]

theorem Runs.execute (run : Runs B n h q e) (eq : e.value = ⟨v.core,v.heap⟩) :
    Executes B n h q v := by
  obtain ⟨g,r,k,_⟩ := run
  rw [eq] at g r k
  exact ⟨g,r,k⟩

def Executes.arena (a : Executes B n h q v) : StepRun h v :=
  ⟨q.mem,a.grow.ext,⟨q.value.out.stack,a.out.root⟩⟩

def completing (w : Params) (t : Tree τ) (slots : Slots τ)
    (xs : Pool τ.T) (v : StackOp τ) : Operation τ :=
  let a := carrying w t v.mem 0 xs (v.mem.length+1) v.value.out
  ⟨a.mem,⟨⟨t,a.value.out,slots⟩,v.value.heap+a.value.heap⟩,v.code ⋄ a.code⟩

theorem completing_ok {xs : Pool τ.T} {r : StackOp τ} {m : Proc (Packet (Frames τ))}
    (w : Params) (slots : Slots τ) (lim : n ≤ B) (le : leaves t ≤ B)
    (v : Stacked B n t h r m) (keys : Keys n xs) (room : m.value.out.length ≤ B) :
    Runs B n h (completing w t slots xs r) (Eval.completing w t slots xs m) := by
  have a := carrying_ok (r:=0) w v.grow.clean lim le v.root v.bound keys
    (by simpa using room) (ample v.root)
  simp only [completing,Eval.completing]
  exact ⟨(v.grow.add a.grow).le (by dsimp only; omega),⟨rfl,rfl,a.root,a.bound⟩,
    by simp only [v.heap,a.heap],by simp only [v.code,a.code]⟩

variable {xs : Pool τ.T} {X : Times τ} {age c : Nat}

theorem live_leaves (a : Active w X age s xs c) (young : age ≤ w.n) :
    leaves s.tree ≤ boundFor w.n := by
  have := a.size
  rw [leaves,vertices_size a.balanced,boundFor]; omega

theorem live_length (a : Active w X age s xs c) (small : Narrow w) :
    s.frames.length ≤ boundFor w.n := by
  have := a.layout.length
  have := narrow_line small
  unfold line boundFor at *
  omega

theorem lim (n : Nat) : n ≤ boundFor n := by unfold boundFor; omega

end Phys
end Interval.Live
