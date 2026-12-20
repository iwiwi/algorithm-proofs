module

public import Interval.LiveChangeEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

abbrev FramesDone (w : Params) (m : Proc (Packet (Frames τ))) (z : Update τ) (h : Nat) :=
  Meets m ⟨z.frames,z.heap⟩ z.work (localSpace w z.heap z.temp+h)

def reframing (w : Params) (a : Path) (t : Tree τ) :
    Frames τ → Proc (Packet (Frames τ))
  | [] => .pure ⟨[],1⟩
  | b::bs =>
    let r := reframing w a t bs
    let z := moving w none a t b.patch (current r.value.out)
    ⟨⟨⟨b.rank,z.value.out⟩ :: r.value.out,1+z.value.heap+r.value.heap⟩,
      call (r.code ⋄ z.code)⟩

theorem reframing_ok {h : Nat} (w : Params) (a : Path) (t : Tree τ)
    (s : Frames τ) (ok : inventory h s) :
    FramesDone w (reframing w a t s) (reframe w a t s) h := by
  induction s with
  | nil => exact ⟨rfl,Nat.le_refl _,by simp [reframing,reframe,Proc.pure,localSpace]; omega⟩
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := ok
    obtain ⟨e,u,v⟩ := ih tail
    obtain ⟨f,y,z⟩ :=
      moving_ok w none a t b.patch (current (reframe w a t bs).frames) head
    simp only [reframing,reframe,e,f]
    exact ⟨rfl,by simp only [call_time,Trace.time]; omega,
      by simp only [call_high,Trace.high,localSpace] at *; omega⟩

def ownerSearch (i : Job τ.T) : Tree τ → Owner τ → Proc Bool
  | .empty,u => output (decide (u.count ≠ 0))
  | .node _ x l r,u =>
    if leftOf x i then descend (ownerSearch i l u.left)
    else descend (ownerSearch i r u.right)

theorem ownerSearch_ok (i : Job τ.T) (t : Tree τ) (u : Owner τ) :
    Visits (ownerSearch i t u) (u.owns i t) (Tick.owner i t) := by
  induction t generalizing u with
  | empty => exact output_ok _
  | node _ x l r il ir =>
    rw [ownerSearch,Owner.owns,Tick.owner]
    split
    · exact (il _).down
    · exact (ir _).down

def popping (w : Params) (t : Tree τ) (i : Job τ.T) :
    Frames τ → Proc (Packet (Frames τ))
  | [] => .pure ⟨[],1⟩
  | b::bs =>
    let find := ownerSearch i t b.patch.bag
    let tail := if find.value then now ⟨bs,0⟩ else popping w t i bs
    let z := revising w none i t b.patch (current tail.value.out)
    ⟨⟨⟨b.rank,z.value.out.1⟩ :: tail.value.out,1+z.value.heap+tail.value.heap⟩,
      call (find.code ⋄ tail.code ⋄ z.code)⟩

theorem popping_ok (w : Params) (t : Tree τ) (i : Job τ.T) (s : Frames τ) :
    let z := pop w t i s
    Exact (popping w t i s) ⟨z.frames,z.heap⟩ z.work (localSpace w z.heap 0) := by
  induction s with
  | nil => exact ⟨rfl,rfl,by simp [popping,pop,Proc.pure,localSpace]⟩
  | cons b bs ih =>
    obtain ⟨e,u,v⟩ := ownerSearch_ok i t b.patch.bag
    obtain ⟨f,y,z⟩ := ih
    simp only [popping,pop,e,liftDeletion]
    split
    · obtain ⟨a,g,h⟩ := revising_ok w none i t b.patch (current bs)
      simp only [now,a]
      exact ⟨rfl,by simp only [call_time,Trace.time,u,g]; omega,
        by simp only [call_high,Trace.high,localSpace] at *; omega⟩
    · obtain ⟨a,g,h⟩ := revising_ok w none i t b.patch (current (pop w t i bs).frames)
      simp only [f,a]
      exact ⟨rfl,by simp only [call_time,Trace.time,u,y,g]; omega,
        by simp only [call_high,Trace.high,localSpace] at *; omega⟩

def evacuating (t : Tree τ) : Frames τ → Proc (Packet (Frames τ))
  | [] => .pure ⟨[],1⟩
  | b::bs =>
    let a := evacuating t bs
    let v := sweeping t b.patch (current a.value.out)
    ⟨⟨⟨b.rank,v.value.patch⟩::a.value.out,1+v.value.cost+a.value.heap⟩,
      call (a.code ⋄ v.code)⟩

theorem evacuating_ok (t : Tree τ) (s : Frames τ) :
    let z := evacuate t s
    Exact (evacuating t s) ⟨z.frames,z.heap⟩ z.work (3*z.heap) := by
  induction s with
  | nil => exact ⟨rfl,rfl,show 1 ≤ 3 by decide⟩
  | cons b bs ih =>
    obtain ⟨e,u,v⟩ := ih
    obtain ⟨f,y,g⟩ := sweeping_ok t b.patch (current (evacuate t bs).frames)
    have eq : (evacuate t bs).work = (evacuate t bs).heap := by cases bs <;> rfl
    simp only [evacuating,evacuate,e,f]
    exact ⟨rfl,by simp only [call_time,Trace.time,u,y,eq]; omega,
      by simp only [call_high,Trace.high]; omega⟩

end Eval
end Interval.Live
