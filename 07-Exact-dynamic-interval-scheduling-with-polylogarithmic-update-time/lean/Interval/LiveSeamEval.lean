module

public import Interval.LiveAVLEval

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

def edgePoint (right : Bool) : Rope τ → Proc (Option (Point τ))
  | .run _ => .pure none
  | .node _ _ _ k l r =>
    let t := if right then edgePoint right r else edgePoint right l
    ⟨some (t.value.getD k),call t.code⟩

theorem edgePoint_ok (right : Bool) (t : Rope τ) :
    Exact (edgePoint right t) (border right t).1 (border right t).2 (border right t).2 := by
  induction t with
  | run => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | node _ _ _ k l r il ir =>
    rw [edgePoint,border]
    split
    · exact ⟨by simp only [ir.eq],by simp [ir.ticks,Nat.add_comm],
        by simp only [call_high]; have := ir.space; omega⟩
    · exact ⟨by simp only [il.eq],by simp [il.ticks,Nat.add_comm],
        by simp only [call_high]; have := il.space; omega⟩

def firstTag : Rope τ → Proc (Tag τ)
  | .run v => output v
  | .node _ _ _ _ l _ => descend (firstTag l)

theorem firstTag_ok (t : Rope τ) : Visits (firstTag t) (front t).1 (front t).2 := by
  induction t with
  | run => exact output_ok _
  | node _ _ _ k l r il ir =>
    simp only [firstTag,front]
    rw [Nat.add_comm]; exact il.down

def merging (k : Point τ) (l r : Rope τ) : Proc (Rope τ) :=
  let start := firstTag r
  if sameTag l.edge start.value then
    let y := edgePoint false r
    match y.value with
    | none => ⟨l,call (start.code ⋄ y.code)⟩
    | some z =>
      let t := cutR z r
      let s := joining z l t.value
      ⟨s.value,call (start.code ⋄ y.code ⋄ t.code ⋄ s.code)⟩
  else
    let s := joining k l r
    ⟨s.value,call (start.code ⋄ s.code)⟩

theorem merging_ok (k : Point τ) (l r : Rope τ) :
    Performs (merging k l r) (Live.merge k l r) := by
  obtain ⟨a,b,c⟩ := firstTag_ok r
  simp only [merging,Live.merge,a]
  split
  · obtain ⟨v,t,h⟩ := edgePoint_ok false r
    rw [v]
    cases (border false r).1 with
    | none =>
      exact ⟨rfl,by simp only [call_time,Trace.time,b,t]; omega,
        by simp only [call_high,Trace.high]; omega⟩
    | some z =>
      obtain ⟨e,u,p⟩ := cutR_ok z r
      obtain ⟨f,w,q⟩ := joining_ok z l (Rope.after z r).tree
      simp only [e]
      exact ⟨f,by simp only [call_time,Trace.time,b,t,u,w]; omega,
        by simp only [call_high,Trace.high]; omega⟩
  · obtain ⟨e,u,p⟩ := joining_ok k l r
    exact ⟨e,by simp only [call_time,Trace.time,b,u]; omega,
      by simp only [call_high,Trace.high]; omega⟩

end Eval
end Interval.Live
